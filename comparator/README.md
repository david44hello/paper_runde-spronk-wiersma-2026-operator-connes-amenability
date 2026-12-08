# Comparator Inputs for `Rsw084`

This folder contains the full 20-declaration minimal-mode comparator challenge (`Challenge.lean`,
covering all 15 numbered paper results plus 5 structure non-vacuity witnesses), its configuration
(`comparator.json`), and a flat-overlay `lakefile.toml` designed for sandboxed `lake comparator`
execution (copy `lean/Rsw084.lean`, `lean/Rsw084/`, `lean/lean-toolchain`, `lean/lake-manifest.json`,
and `comparator/*` into one flat directory, then run `lake comparator` against `comparator.json`).

The standalone Mathlib-only Palomar comparator configuration (`RegistryChallenge` vs
`RegistrySolution`, 7 flagship pure-Mathlib theorems) lives directly in `lean/comparator.json`.

Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
