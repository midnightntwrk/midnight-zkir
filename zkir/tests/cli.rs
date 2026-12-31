// This file is part of midnight-zkir.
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

//! Tests of the `zkir` command line tool. They need the `binary` feature.

use std::fs;
use std::path::{Path, PathBuf};
use std::process::Command;

const ONE_INPUT: &str = r#"{
    "version": { "major": 3, "minor": 0 },
    "do_communications_commitment": false,
    "inputs": [{ "name": "%a", "type": "Scalar<BLS12-381>" }],
    "outputs": [],
    "instructions": [{ "op": "assert", "cond": "%a" }]
}"#;

/// Needs more rows than [`ONE_INPUT`].
const TWO_INPUTS: &str = r#"{
    "version": { "major": 3, "minor": 0 },
    "do_communications_commitment": false,
    "inputs": [
        { "name": "%a", "type": "Scalar<BLS12-381>" },
        { "name": "%b", "type": "Scalar<BLS12-381>" }
    ],
    "outputs": [],
    "instructions": [
        { "op": "assert", "cond": "%a" },
        { "op": "add", "a": "%a", "b": "%b", "output": "%c" },
        { "op": "constrain_bits", "val": "%c", "bits": 200 }
    ]
}"#;

/// Creates an empty directory holding the given `(file name, contents)` pairs.
fn ir_dir(test: &str, files: &[(&str, &str)]) -> PathBuf {
    let dir = Path::new(env!("CARGO_TARGET_TMPDIR")).join(test);
    if dir.exists() {
        fs::remove_dir_all(&dir).unwrap();
    }
    fs::create_dir_all(&dir).unwrap();
    for (name, contents) in files {
        fs::write(dir.join(name), contents).unwrap();
    }
    dir
}

/// Runs a mock compile command and returns its `(k=.., rows=..)` reports, in order.
fn mock_compile(command: &str, path: &Path) -> Vec<String> {
    let output = Command::new(env!("CARGO_BIN_EXE_zkir"))
        .arg(command)
        .arg(path)
        .output()
        .unwrap();
    let stderr = String::from_utf8(output.stderr).unwrap();
    assert!(output.status.success(), "{command} failed: {stderr}");
    stderr
        .lines()
        .filter_map(|line| line.find("(k=").map(|at| line[at..].to_owned()))
        .collect()
}

#[test]
fn mock_compile_many_finds_a_file_name_with_a_dot() {
    let dir = ir_dir("dotted_name", &[("counter.one.zkir", ONE_INPUT)]);
    assert_eq!(mock_compile("mock-compile-many", &dir).len(), 1);
    // The first run also wrote `counter.one.bzkir`, which must be found by itself.
    fs::remove_file(dir.join("counter.one.zkir")).unwrap();
    assert_eq!(mock_compile("mock-compile-many", &dir).len(), 1);
}

#[test]
fn mock_compile_many_does_not_mix_up_names_that_share_a_prefix() {
    let dir = ir_dir(
        "shared_prefix",
        &[
            ("counter.zkir", ONE_INPUT),
            ("counter.two.zkir", TWO_INPUTS),
        ],
    );
    let one = mock_compile("mock-compile", &dir.join("counter.zkir"));
    let two = mock_compile("mock-compile", &dir.join("counter.two.zkir"));
    assert_ne!(one, two);
    assert_eq!(mock_compile("mock-compile-many", &dir), [one, two].concat());
}
