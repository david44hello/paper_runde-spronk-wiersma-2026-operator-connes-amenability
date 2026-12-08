# Measure-Theoretic Tensor-Product Additivity for Exponentially Decaying Kernels (Runde–Spronk–Wiersma 2026) — Lean 4 Formalization

What is in this repository:

- [`lean/`](lean/) — Lean 4 formalization (`Rsw084`), featuring the standalone Mathlib-only Palomar challenge/solution pair (`RegistryChallenge.lean` / `RegistrySolution.lean`) comparing Proposition 4.3 (`Rsw084Registry.thm_measure_tensor_additivity`, measure-theoretic tensor-product additivity modulo `O((1 + r)^{1/k} e^{-δ r})` for finite Borel measures `ν` on `ℝ` restricted to `[a, δ)`), together with supporting companion library modules in `Rsw084/`, `PrintAxioms.lean`, `CLAIM_MAP.tsv`, `formalization.yaml`, and `scripts/check.sh`.
- [`comparator/`](comparator/) — Full 20-declaration companion minimal-mode `lake comparator` challenge (`Challenge.lean`, `comparator.json`, `lakefile.toml`).

The paper itself (*Runde, Spronk, and Wiersma's (2026) connected-group and tensor-product problems for Fourier–Stieltjes algebras have negative answers*, `v1.01`, Zenodo `10.5281/zenodo.24959372`, Hexagon `2612.00745`) lives on the `main` branch.

Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
