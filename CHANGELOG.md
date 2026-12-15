# Changelog

## Unreleased

- feat: new instruction `Inv0`, which inverts like `Inv` but maps zero to
  zero, on every type `Inv` supports.
- feat: new instructions `EcGenerator` and `EcIdentity`, which load the
  generator (the one `EcMulGenerator` multiplies) or the identity of the curve
  of the given point type.

## ZKIR 4.0.0-rc.2

Second ZKIR 4 release candidate. It covers everything since ZKIR 3.2.0,
including the changes previously shipped in `4.0.0-rc.1`. New since
`4.0.0-rc.1`: `cond_select` on accumulators, the `verifyProof` WASM binding,
and a guarded-off `inner_proof` no longer consumes a witness.

### ZKIR 4: a new major version

This release was first planned as a ZKIR 3.x minor version (3.3), and is
instead ZKIR 4. Its IR is not compatible with ZKIR 3, so this crate handles
ZKIR 4 only; ZKIR 3 stays on the `zkir-v3` branch and the 3.x releases.

- breaking: the JSON loader accepts only `{ "major": 4, "minor": 0 }`. The
  minor version restarts at 0, and `IrMinorVersion` has the single variant
  `V0`. Nothing is gated on the version.
- breaking: the binary tags are bumped: `ir-source[v4-generic]`,
  `ir-instruction[v4]`, `ir-type[v2]`, `zkir-typed-identifier[v2]` and
  `ir-minor-version[v4]`, and so the prover key's tag is
  `prover-key[v8](ir-source[v4-generic])`. ZKIR 3 files are refused by tag.
- breaking: the crates are versioned 4.x, and the WASM bindings are published
  to npm as `@midnightntwrk/zkir-v4` and `@midnight-ntwrk/zkir-v4`.
- The `zkir-precompiles` test circuits and the `test-artifacts` flake output
  are removed; they belong with their consumer, midnight-ledger.

### IR language

- Add the `prepare_verification` and `inner_proof` instructions, with the
  circuit's verifying keys carried in `IrSource::inner_vks`.
- Add the `Accumulator` type and the `accumulate` and `verify_accumulator`
  instructions. `prepare_verification` outputs an accumulator, which must
  reach exactly one `verify_accumulator` (possibly through `accumulate`).
- `cond_select` supports `Accumulator`s. It consumes both, so the one not
  selected is never verified.
- breaking: an `inner_proof` whose guard is `false` no longer consumes a
  witness. `ProofPreimage::inner_proofs` must hold one entry for each
  guarded-on `inner_proof`, in instruction order, and no blank entries for
  guarded-off ones.

### WASM bindings

- Add `verifyProof`, which verifies a proof off-circuit, pairing included.

### Dependencies

- Move to midnight-zk-stdlib 3.0.0-rc.2 and transient-crypto 4.0.0-rc.0.
  Verifier keys now record how many accumulators their proofs carry. The
  range-check chip replaces the pow2range chip, so circuits use one
  range-check group instead of four pow2range columns. This changes the
  verifying keys of every circuit, and keys generated with ZKIR 3 or with
  midnight-zk-stdlib 3.0.0-rc.1 are rejected.

## ZKIR 3.2.0

First final (non-pre-release) ZKIR 3.x release. It covers everything since
the repository was split out of midnight-ledger at `zkir-3.0.0-rc.1`,
including the changes previously shipped only in `3.1.0-rc.1`, `3.2.0-rc.1`
and `3.2.0-rc.2`.

### IR language

- feat: accept IR version 3.2 (`IrMinorVersion::V2`, now the default); 3.0
  and 3.1 IR still loads. The minor version is a label only: no instruction
  is gated on it.
- feat: new types `Bool`, `Byte`, and `Bytes(n)` (`1 <= n <= 2^24`), which
  generalizes `Bytes32`.
- feat: new instructions `Slice`, `Nth`, `Concat`, `Reverse`,
  `LoadConstant`, `Sha512`, `And`, `Or`, `Xor`, `ToBytes`, `FromBytes`,
  `BytesIntoNatives` and `BytesFromNatives`.
- feat: `ToBytes`/`FromBytes` support all prime-field types, including
  `JubjubScalar`. `FromBytes` accepts any length and reduces modulo the field
  order, for example to reduce a SHA-512 digest into a `Curve25519Scalar`.
- feat: `ToBytes`/`FromBytes` support curve points in compressed form:
  ed25519-style 32 bytes for `JubjubPoint` and `Curve25519Point`, and SEC1
  33 bytes for `Secp256k1Point` and `Secp256r1Point`, with the identity
  encoded as 33 zero bytes. Non-canonical point encodings are rejected.
- feat: `Add`, `Mul`, `Neg`, `Inv`, `TestEq`, `ConstrainEq` and `CondSelect`
  support `JubjubScalar`.
- feat: `EcMulGenerator` supports `Secp256r1Scalar` and `Curve25519Scalar`.
- deprecated: `IntoBytes32`, `FromBytes32`, `ReverseBytes`,
  `Bytes32IntoLowHigh`, `Bytes32FromLowHigh`, `DivModPowerOfTwo` and
  `ReconstituteField`. They are kept for ZKIR 3.0 compatibility. Use
  `ToBytes`, `FromBytes`, `Reverse`, `BytesIntoNatives` and
  `BytesFromNatives` instead.

### Fixes

- fix: `ReconstituteField` constrains its result to the canonical
  representation. The previous range checks allowed
  `divisor * 2^bits + modulus` to exceed the field modulus and wrap around.
- fix: decoding circuit inputs rejects non-canonical encodings. Previously,
  for example, a Jubjub point whose `x` coordinate had been tampered with
  could decode to the same point.
- fix: keep the ZKIR 3.0 binary layout of `Instruction` and `IrType` and the
  ZKIR 3.0 circuit for `Encode` on `Bytes(32)`, so existing 3.0 IR keeps its
  serialization.

### Performance

- perf: avoid eager error construction and redundant clones (enforced by
  the clippy `or_fun_call` and `redundant_clone` lints).

### Dependencies

- Bump `midnight-circuits` to 7.3.0 and `midnight-zk-stdlib` to 2.4.0, and
  move off their deprecated coordinate accessors. SEC1 `ToBytes`/`FromBytes`
  keep encoding the identity as 33 zero bytes with the new accessors.
- Update `rustls` to 0.23.45 (cargo audit) and apply further `cargo audit`
  fixes.

### Packaging and release

- breaking: the `zkir-v3` crates are consolidated into `midnight-zkir` 3.x
  and `midnight-zkir-wasm` 3.x. The major version now separates v2 from v3,
  and the v2 crates are no longer built from this repository.
- The WASM bindings are published to npm as `@midnightntwrk/zkir-v3` and
  `@midnight-ntwrk/zkir-v3`. The JavaScript API is unchanged from
  3.0.0-rc.1.
- Add Prepare/Publish release workflows: npm dist-tags for pre-releases and
  crates.io publishing for final releases.
- Add the ZKIR v3 language specification and Agda mechanization under
  `zkir-spec`.
