// This file is part of midnight-ledger.
// Copyright (C) Midnight Foundation
// SPDX-License-Identifier: Apache-2.0
// Licensed under the Apache License, Version 2.0 (the "License");
// You may not use this file except in compliance with the License.
// You may obtain a copy of the License at
// http://www.apache.org/licenses/LICENSE-2.0
// Unless required by applicable law or agreed to in writing, software
// distributed under the License is distributed on an "AS IS" BASIS,
// WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
// See the License for the specific language governing permissions and
// limitations under the License.

//! The `accumulate` instruction.
//!
//! An `Accumulator` value is always collapsed and fixed-base-resolved: one
//! point per side, with scalar one. Its pairing is left to the outer verifier,
//! once `verify_accumulator` exposes it.

use std::collections::HashSet;

use anyhow::{anyhow, bail};
use group::ff::Field;
use midnight_circuits::hash::poseidon::PoseidonChip;
use midnight_circuits::verifier::{Accumulator, AssignedAccumulator, Msm, Point};
use midnight_curves::Bls12;
use midnight_proofs::{circuit::Layouter, plonk::Error, poly::PolynomialLabel};
use midnight_zk_stdlib::ZkStdLib;
use transient_crypto::curve::outer;
use transient_crypto::proofs::DeferredAccumulator;

use crate::ir::{Identifier, Instruction as I, IrSource, Operand};
use crate::ir_types::IrType;

/// The accumulator a guarded-off instruction produces, which satisfies the
/// pairing invariant by construction.
pub fn trivial_accumulator() -> DeferredAccumulator {
    from_accumulator(&Accumulator::trivial(&[])).expect("the trivial accumulator is collapsed")
}

/// `None` unless `acc` is collapsed and fixed-base-resolved: one variable base
/// per side, with scalar one.
pub fn from_accumulator(acc: &Accumulator<Bls12>) -> Option<DeferredAccumulator> {
    let side = |msm: Msm<Bls12>| match (&msm.bases()[..], &msm.scalars()[..]) {
        ([Point::Variable(p)], [s]) if *s == outer::Scalar::ONE => Some((*p).into()),
        _ => None,
    };
    Some(DeferredAccumulator {
        lhs: side(acc.lhs())?,
        rhs: side(acc.rhs())?,
    })
}

/// Inverse of [`from_accumulator`].
pub fn to_accumulator(acc: DeferredAccumulator) -> Accumulator<Bls12> {
    let side = |p: outer::Affine| {
        Msm::new(
            &[Point::Variable(p.into())],
            &[outer::Scalar::ONE],
            &[PolynomialLabel::NoLabel],
        )
    };
    Accumulator::new(side(acc.lhs), side(acc.rhs))
}

/// Rejects `acc` unless it is collapsed and fixed-base-resolved, as it must be
/// before it is converted to public-input form.
pub fn check_collapsed(acc: &AssignedAccumulator<Bls12>) -> Result<(), Error> {
    if !acc.is_collapsed() {
        return Err(Error::Synthesis(
            "the accumulator is not collapsed and fixed-base-resolved".into(),
        ));
    }
    Ok(())
}

/// Off-circuit `accumulate`: accumulates `accs` and collapses the
/// result.
pub fn accumulate_offcircuit(accs: &[DeferredAccumulator]) -> anyhow::Result<DeferredAccumulator> {
    if accs.len() < 2 {
        bail!("`accumulate` needs at least two accumulators");
    }
    let accs: Vec<_> = accs.iter().copied().map(to_accumulator).collect();
    // The hash must match the in-circuit one, `std.poseidon_chip()`.
    let mut acc = Accumulator::accumulate::<PoseidonChip<outer::Scalar>>(&accs);
    acc.collapse();
    from_accumulator(&acc).ok_or_else(|| anyhow!("an accumulated accumulator failed to collapse"))
}

/// In-circuit counterpart of [`accumulate_offcircuit`].
pub fn accumulate_incircuit(
    std: &ZkStdLib,
    layouter: &mut impl Layouter<outer::Scalar>,
    accs: &[AssignedAccumulator<Bls12>],
) -> Result<AssignedAccumulator<Bls12>, Error> {
    if accs.len() < 2 {
        return Err(Error::Synthesis(
            "`accumulate` needs at least two accumulators".into(),
        ));
    }
    // `accumulate` hashes the public-input form of its inputs.
    accs.iter().try_for_each(check_collapsed)?;
    let bls = std.bls12_381();
    let scalar_chip = bls.scalar_field_chip();
    let mut acc =
        AssignedAccumulator::accumulate(layouter, bls, scalar_chip, std.poseidon_chip(), accs)?;
    acc.collapse(layouter, bls, scalar_chip)?;
    Ok(acc)
}

/// Tracks that each accumulator is consumed exactly once, by `accumulate`,
/// `cond_select` or `verify_accumulator`: a dropped one is an unchecked proof.
#[derive(Default)]
struct AccumulatorUses<'a> {
    produced: HashSet<&'a Identifier>,
    /// Produced but not yet consumed, in instruction order.
    pending: Vec<&'a Identifier>,
}

impl<'a> AccumulatorUses<'a> {
    /// Records a new accumulator.
    fn produce(&mut self, id: &'a Identifier) -> anyhow::Result<()> {
        if !self.produced.insert(id) {
            bail!("accumulator {} is rebound", id.0);
        }
        self.pending.push(id);
        Ok(())
    }

    /// Whether `op` names an accumulator, consumed or not.
    fn is_accumulator(&self, op: &Operand) -> bool {
        matches!(op, Operand::Variable(id) if self.produced.contains(id))
    }

    /// Records the single use of an accumulator.
    fn consume(&mut self, op: &Operand) -> anyhow::Result<()> {
        let pos = match op {
            Operand::Variable(id) => self.pending.iter().position(|p| *p == id),
            _ => None,
        }
        .ok_or_else(|| {
            anyhow!(
                "{op:?} is not an unconsumed accumulator: each one must be consumed exactly once"
            )
        })?;
        self.pending.remove(pos);
        Ok(())
    }

    /// Rejects an accumulator left unconsumed.
    fn finish(&self) -> anyhow::Result<()> {
        if let Some(id) = self.pending.first() {
            bail!(
                "accumulator {} is never verified: it must reach a `verify_accumulator`",
                id.0
            );
        }
        Ok(())
    }
}

impl I {
    /// The accumulator this instruction produces, if any.
    fn accumulator_output(&self) -> Option<&Identifier> {
        match self {
            I::PrepareVerification { output, .. }
            | I::Accumulate { output, .. }
            | I::PrivateInput {
                val_t: IrType::Accumulator,
                output,
                ..
            }
            | I::PublicInput {
                val_t: IrType::Accumulator,
                output,
                ..
            }
            | I::LoadConstant {
                val_t: IrType::Accumulator,
                output,
                ..
            } => Some(output),
            _ => None,
        }
    }
}

impl IrSource {
    /// Number of `verify_accumulator` instructions in this circuit.
    pub fn accumulator_count(&self) -> usize {
        self.instructions
            .iter()
            .filter(|i| matches!(i, I::VerifyAccumulator { .. }))
            .count()
    }

    /// Rejects an accumulator that is dropped or used twice.
    pub(crate) fn check_accumulator_lifecycle(&self) -> anyhow::Result<()> {
        let mut accs = AccumulatorUses::default();
        // An accumulator input is unchecked, like a witnessed one.
        for input in self
            .inputs
            .iter()
            .filter(|i| matches!(i.val_t, IrType::Accumulator))
        {
            accs.produce(&input.name)?;
        }
        for ins in self.instructions.iter() {
            match ins {
                I::Accumulate { inputs, .. } => {
                    inputs.iter().try_for_each(|op| accs.consume(op))?
                }
                I::VerifyAccumulator { input } => accs.consume(input)?,
                // Selecting consumes both: the one not selected is never
                // verified, as with a guarded-off `prepare_verification`.
                I::CondSelect { a, b, output, .. }
                    if accs.is_accumulator(a) || accs.is_accumulator(b) =>
                {
                    accs.consume(a)?;
                    accs.consume(b)?;
                    accs.produce(output)?;
                }
                _ => {}
            }
            if let Some(output) = ins.accumulator_output() {
                accs.produce(output)?;
            }
        }
        accs.finish()
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn accumulation_needs_two_accumulators() {
        let acc = accumulate_offcircuit(&[trivial_accumulator(), trivial_accumulator()]).unwrap();
        assert_eq!(acc, trivial_accumulator());
        assert!(accumulate_offcircuit(&[acc]).is_err());
    }
}
