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

use group::Group;
use midnight_circuits::instructions::AssignmentInstructions;
use midnight_curves::{JubjubSubgroup, curve25519, k256, p256};
use midnight_proofs::{circuit::Layouter, plonk::Error};
use midnight_zk_stdlib::ZkStdLib;

use crate::{
    ir_instructions::F,
    ir_types::{CircuitValue, IrType, IrValue},
};

/// The generator of the curve of point type `t`, the one `EcMulGenerator`
/// multiplies. Supported on `JubjubPoint`, `Secp256k1Point`,
/// `Secp256r1Point` and `Curve25519Point`.
///
/// # Errors
///
/// This function results in an error if `t` is not supported.
pub fn ec_generator(t: &IrType) -> Result<IrValue, anyhow::Error> {
    use IrValue::*;
    match t {
        IrType::JubjubPoint => Ok(JubjubPoint(JubjubSubgroup::generator())),
        IrType::Secp256k1Point => Ok(Secp256k1Point(k256::K256::generator())),
        IrType::Secp256r1Point => Ok(Secp256r1Point(p256::P256::generator())),
        IrType::Curve25519Point => Ok(Curve25519Point(curve25519::Curve25519Subgroup::generator())),
        _ => Err(anyhow::anyhow!("Unsupported generator of {t:?}")),
    }
}

/// The identity of the curve of point type `t`. Supported on the same types
/// as [`ec_generator`].
///
/// # Errors
///
/// This function results in an error if `t` is not supported.
pub fn ec_identity(t: &IrType) -> Result<IrValue, anyhow::Error> {
    use IrValue::*;
    match t {
        IrType::JubjubPoint => Ok(JubjubPoint(JubjubSubgroup::identity())),
        IrType::Secp256k1Point => Ok(Secp256k1Point(k256::K256::identity())),
        IrType::Secp256r1Point => Ok(Secp256r1Point(p256::P256::identity())),
        IrType::Curve25519Point => Ok(Curve25519Point(curve25519::Curve25519Subgroup::identity())),
        _ => Err(anyhow::anyhow!("Unsupported identity of {t:?}")),
    }
}

/// Assigns a fixed (constant) in-circuit value from a concrete [`IrValue`].
///
/// Unlike [`assign_incircuit`](crate::ir_instructions::assign::assign_incircuit),
/// which assigns (possibly secret) witness values supplied by the prover, this
/// bakes `value` into the circuit as a constant via `assign_fixed`. The value is
/// known at keygen time and is therefore part of the circuit definition.
///
/// Supported on every value type.
pub fn assign_constant_incircuit(
    std_lib: &ZkStdLib,
    layouter: &mut impl Layouter<F>,
    value: &IrValue,
) -> Result<CircuitValue, Error> {
    match value {
        IrValue::Native(x) => std_lib
            .assign_fixed(layouter, x.0)
            .map(CircuitValue::Native),

        IrValue::Bool(b) => std_lib.assign_fixed(layouter, *b).map(CircuitValue::Bool),

        IrValue::Byte(b) => std_lib.assign_fixed(layouter, *b).map(CircuitValue::Byte),

        IrValue::Bytes(bs) => std_lib
            .assign_many_fixed(layouter, bs)
            .map(CircuitValue::Bytes),

        IrValue::JubjubPoint(p) => std_lib
            .jubjub()
            .assign_fixed(layouter, *p)
            .map(CircuitValue::JubjubPoint),

        IrValue::JubjubScalar(s) => std_lib
            .jubjub()
            .assign_fixed(layouter, *s)
            .map(CircuitValue::JubjubScalar),

        IrValue::Secp256k1Point(p) => std_lib
            .secp256k1()
            .assign_fixed(layouter, *p)
            .map(CircuitValue::Secp256k1Point),

        IrValue::Secp256k1Base(s) => (std_lib.secp256k1().base_field_chip())
            .assign_fixed(layouter, *s)
            .map(CircuitValue::Secp256k1Base),

        IrValue::Secp256k1Scalar(s) => (std_lib.secp256k1().scalar_field_chip())
            .assign_fixed(layouter, *s)
            .map(CircuitValue::Secp256k1Scalar),

        IrValue::Secp256r1Point(p) => std_lib
            .p256()
            .assign_fixed(layouter, *p)
            .map(CircuitValue::Secp256r1Point),

        IrValue::Secp256r1Base(s) => (std_lib.p256().base_field_chip())
            .assign_fixed(layouter, *s)
            .map(CircuitValue::Secp256r1Base),

        IrValue::Secp256r1Scalar(s) => (std_lib.p256().scalar_field_chip())
            .assign_fixed(layouter, *s)
            .map(CircuitValue::Secp256r1Scalar),

        IrValue::Curve25519Point(p) => std_lib
            .curve25519()
            .assign_fixed(layouter, *p)
            .map(CircuitValue::Curve25519Point),

        IrValue::Curve25519Base(s) => (std_lib.curve25519().base_field_chip())
            .assign_fixed(layouter, *s)
            .map(CircuitValue::Curve25519Base),

        IrValue::Curve25519Scalar(s) => (std_lib.curve25519().scalar_field_chip())
            .assign_fixed(layouter, *s)
            .map(CircuitValue::Curve25519Scalar),
    }
}
