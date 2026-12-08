# `Rsw084` — Lean 4 Formalization

The paper's link is on the [front page of this repository](https://github.com/david44hello/paper_runde-spronk-wiersma-2026-operator-connes-amenability).

This directory contains a machine-checked Lean 4.35.0 formalization of Proposition 4.3 (`Rsw084Registry.thm_measure_tensor_additivity`, measure-theoretic tensor-product additivity for finite Borel measures integrated against exponentially decaying kernels modulo `O((1 + r)^{1/k} e^{-δ r})`) as the standalone Mathlib-only Palomar Comparator target (`RegistryChallenge.lean` / `RegistrySolution.lean`), together with supporting companion library modules under `Rsw084/` covering the remaining analytical, algebraic, representation-theoretic, Lie-algebraic, and congruence-subgroup engines of the paper (`20` companion declarations in `Rsw084.Paper.Statements`, not selected in `lean/comparator.json`).

Every declaration in `Rsw084/` and `RegistrySolution.lean` is proved from Lean's three standard axioms (`propext`, `Classical.choice`, `Quot.sound`) alone, with zero custom axioms, zero `native_decide`, zero `maxHeartbeats` overrides, and zero `sorry` (statement-side Comparator scaffolding with open `sorry` placeholders lives solely in `RegistryChallenge.lean` and `../comparator/Challenge.lean`). Classical external locally-compact-group, operator-space, semisimple Lie-group, and arithmetic-lattice bridges used by the paper outside Lean are documented explicitly in [`WHAT_TO_READ.md`](WHAT_TO_READ.md), [`AUDIT_NOTES.md`](AUDIT_NOTES.md), and [`formalization.yaml`](formalization.yaml).

For a complete map of modules, proof routes, and external literature bridges, see [`WHAT_TO_READ.md`](WHAT_TO_READ.md).

## How to verify

Install `elan` (which picks up `lean-toolchain` automatically) and run from this directory:

```bash
bash scripts/check.sh
```

The command ends with:

```text
Audited 20 distinct declarations across 20 mapped rows (1 unmapped).
PASS Published AUDIT.md matches the permitted axiom reports.
PASS Build, source scan and mapped declaration audit.
```

To inspect the headline theorem types and kernel axiom lists directly in seconds, run:

```bash
lake env lean PrintAxioms.lean
```

Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
