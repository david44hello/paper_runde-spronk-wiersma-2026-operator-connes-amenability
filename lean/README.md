# `Rsw084` — Lean 4 Formalization

The paper's link is on the [front page of this repository](https://github.com/david44hello/paper_runde-spronk-wiersma-2026-operator-connes-amenability).

This directory contains a machine-checked Lean 4 formalization of the analytical, algebraic, representation-theoretic, Lie-algebraic, measure-theoretic, and congruence-subgroup engines powering all 15 numbered results (`Lemmas 2.1, 3.1, 3.2, 4.1, B.1`, `Propositions 2.2, 3.3, 4.2, 4.3, 4.4, 4.5, 4`, and `Theorems 1–3`) plus five explicit structure non-vacuity witnesses.

Every declaration in `Rsw084/` and `RegistrySolution.lean` is proved from Lean's three standard axioms (`propext`, `Classical.choice`, `Quot.sound`) alone, with zero custom axioms, zero `native_decide`, zero `maxHeartbeats` overrides, and zero `sorry` (statement-side Comparator scaffolding with open `sorry` placeholders lives solely in `RegistryChallenge.lean` and `../comparator/Challenge.lean`). Classical external locally-compact-group, operator-space, semisimple Lie-group, and arithmetic-lattice bridges not yet in Mathlib are documented explicitly in [`WHAT_TO_READ.md`](WHAT_TO_READ.md), [`AUDIT_NOTES.md`](AUDIT_NOTES.md), and [`formalization.yaml`](formalization.yaml).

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
