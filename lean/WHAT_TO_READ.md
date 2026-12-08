# What to Read (`Rsw084`)

A concise reader's map of the Lean 4 formalization of *Runde, Spronk, and Wiersma's (2026) connected-group and tensor-product problems for Fourier–Stieltjes algebras have negative answers* (`v1.01`).

## 1. Start Here: Frozen Statements & Comparator Interfaces

| File | Role |
|---|---|
| [`RegistryChallenge.lean`](RegistryChallenge.lean) | Standalone Mathlib-only 1-theorem Palomar challenge (`57` lines, pure term-mode, zero custom definitions, zero library imports, `1` open `sorry` placeholder for `Rsw084Registry.thm_measure_tensor_additivity`, sole declaration selected by `lean/comparator.json`) |
| [`RegistrySolution.lean`](RegistrySolution.lean) | Proved standalone solution matching `RegistryChallenge.lean` verbatim (`0` `sorry`) |
| [`PrintAxioms.lean`](PrintAxioms.lean) | Quick public `#check` and `#print axioms` verification for 7 companion library declarations in `Rsw084` (outside `lean/comparator.json`) |
| [`Rsw084/Paper/Statements.lean`](Rsw084/Paper/Statements.lean) | All 15 numbered paper results plus 5 structure non-vacuity witnesses (`0` `sorry`) |
| [`../comparator/Challenge.lean`](../comparator/Challenge.lean) | Full 20-declaration minimal-mode comparator challenge |
| [`CLAIM_MAP.tsv`](CLAIM_MAP.tsv) | Paper-claim to Lean-declaration mapping with exact TeX line numbers |
| [`PROOF_STEPS.tsv`](PROOF_STEPS.tsv) | Module-by-module proof route index |
| [`formalization.yaml`](formalization.yaml) | Formalization metadata, MSC 2020 tags, and verified background DOIs |

## 2. Core Definitions (`Rsw084/Defs/`)

- [`Rsw084/Defs/DiscreteCsw.lean`](Rsw084/Defs/DiscreteCsw.lean): Exact Schur-orthogonality isometric embedding `schurEmbed`, pure tensor `pureTensor`, Hilbert inner product `tensorInner`, adjoint `schurAdjoint`, orthogonal central-projection block-norm bound `HasOrthogonalBlockBound`, concrete `SL(3, ℤ)` principal congruence subgroups `sl3ZCongruence` and coset diagonals `sl3ZCongruenceDiag`, and non-vacuous envelopes `DiscreteCswSystem` and `Sl3zObstructionSystem`.
- [`Rsw084/Defs/RankOneSlowDual.lean`](Rsw084/Defs/RankOneSlowDual.lean): Rising factorial `pochhammerR`, Gauss hypergeometric series `hyp2F1Term` / `hyp2F1`, exact spherical functions `phiFamilyA` (`Spin(n, 1)`) and `phiFamilyB` (`SU~(n, 1)`), scalar Hermitian-form ratio `scalarHermitianRatio`, Kraljević step-2 edge lattice `kraljevicShift` / `kraljevicDeleted` / `kraljevicLattice` / `kraljevicUndeleted`, and central character `centralChar`.
- [`Rsw084/Defs/Derivations.lean`](Rsw084/Defs/Derivations.lean): Bimodule derivations (`IsBimoduleDerivation`, `IsInnerBimoduleDerivation`), connected-space ideal splitting `ConnectedIdealSplitting`, additive-exponent quotient algebra `AdditiveQuotientData`, dichotomy `NonAmenableConnectedObstruction`, Weil metaplectic weight sums `weilWeightSumOdd` / `weilWeightSumDual`, `lieBracketSpan`, and Lie centers `lieCenter1` / `lieCenter2`.
- [`Rsw084/Defs/VirtualDiagonals.lean`](Rsw084/Defs/VirtualDiagonals.lean): Fubini slice predicates `IsSeparatelyWeakStarCont` / `InFubiniProduct`, non-unital dual Banach algebra framework `DualBanachAlg`, `DualUnitalBimodule`, `WeakStarBoundedDeriv`, and finite discrete diagonal constructions (`discreteDiag`, `diagContract`, `diagLeftAct`, `diagRightAct`).

## 3. Proof Architecture (`Rsw084/Proofs/`)

- [`Rsw084/Proofs/DiscreteEngine.lean`](Rsw084/Proofs/DiscreteEngine.lean) → Theorem 2 (`thm_2_discrete`): Bolzano–Weierstrass diagonal exclusion (`dist ≥ 1/2`, sharper than the paper's `1/4`), Goursat's isomorphism for finite simple quotients `|G/N| > |G/K|`, exact Hilbert-space Schur-orthogonality `1/k` decay, orthogonal central-projection `ℓ¹`-summability, finite-multiplicity `c_0`-vanishing, full `DiscreteCswSystem` separation, and explicit `DiscreteCswSystem` non-vacuity witness.
- [`Rsw084/Proofs/Sl3zObstruction.lean`](Rsw084/Proofs/Sl3zObstruction.lean) → Proposition 4 (`prop_4_sl3z`): Concrete `SL(3, ℤ)` principal congruence subgroup divisibility order, finite-intersection `lcm` cofinality, exact coset-constant diagonal commutation, `Sl3zObstructionSystem` `K_fd`-obstruction equivalence, and explicit non-vacuity witness.
- [`Rsw084/Proofs/KraljevicAndScalar.lean`](Rsw084/Proofs/KraljevicAndScalar.lean) → Proposition 4.2 Parts 1 & 3 (`prop_4_2_slow_dual`): Kraljević step-2 edge-lattice spectral gap `t = n - ν ≥ 1` for all non-scalar parameters `p ∈ ℝ^{n-1}` (`n ≥ 3`), complete scalar `c_{p,q}` positivity and pole/non-pole non-unitarity for `|α| > t`, and central-character arc injectivity on `(-1/4, 1/4)`.
- [`Rsw084/Proofs/Hypergeometric.lean`](Rsw084/Proofs/Hypergeometric.lean) → Lemma 4.1 (`lem_4_1_Fk`), Proposition 4.2 Part 2 (`prop_4_2_slow_dual`), and Proposition 4.3 (`prop_4_3_additivity`): Cauchy–Schwarz/Schmidt decay bound, `k`-th root extraction, unified `{}_2F_1` hypergeometric positivity and quantitative `O(e^{-(t + γ)r})` asymptotics via MVT telescoping for Families A and B, asymptotic exponent uniqueness, and Bochner-integral / dominated-convergence exact measure-theoretic tensor-product additivity.
- [`Rsw084/Proofs/LieAndSpectralGap.lean`](Rsw084/Proofs/LieAndSpectralGap.lean) → Lemmas 3.1, 3.2, B.1 and Proposition 4.4 (`lem_3_1_levi_lift`, `lem_3_2_mautner`, `lem_b_1_n1`, `prop_4_4_spectral_gap`): Lie-lift uniqueness and inverse-limit centralizing, unitary contracting-element invariance, Mautner Lie ideal, Hausdorff compact-kernel intersection, radical-commutator Lie ideal `n₁ = [s₁, n₁] ⊔ [n₁, n₁]`, second-center non-triviality, Weil weight sums `W_d = d²/2` and `W_e = e(e + 1)/2`, strong dimension induction, and `k ≥ k₀ + 1` `L²` threshold.
- [`Rsw084/Proofs/ConnectedDerivations.lean`](Rsw084/Proofs/ConnectedDerivations.lean) → Lemma 2.1, Propositions 2.2, 3.3, 4.5, and Theorem 1 (`lem_2_1_quotient`, `prop_2_2_sl2r`, `prop_3_3_case1`, `prop_4_5_case2`, `thm_1_connected`): Quotient derivation pullback, Repka-additive `SL(2, ℝ)` derivation, connected-space ideal-splitting non-inner projection derivation, Case 2 commutation homomorphism and additive quotient derivation, connected-group dichotomy, and non-vacuity witnesses.
- [`Rsw084/Proofs/VirtualDiagonals.lean`](Rsw084/Proofs/VirtualDiagonals.lean) → Theorem 3 (`thm_3_vdiag`): Fubini predual slice equivalence, full bidirectional Operator Johnson Criterion (proving unitality in the forward direction and quotient-predual derivation in the converse), discrete/compact/abelian norm-1 diagonal mechanisms, and concrete `DualBanachAlg` witness on `ℂ`.

## 4. Classical External Literature Bridges & Proof Notes

All proofs inside `Rsw084/` and `RegistrySolution.lean` rely strictly on Mathlib and Lean's three standard axioms (`propext`, `Classical.choice`, `Quot.sound`). Mathlib `v4.35.0` does not yet formalize locally compact group `C*`-algebras, Fourier–Stieltjes algebras `B(G)`, Effros–Ruan operator spaces, or deep semisimple Lie / arithmetic lattice structure theorems; accordingly, the paper's classical external bridges (Gleason–Montgomery–Zippin–Yamabe, Levi's theorem, Iwasawa's theorem, Langlands classification, Kraljević's `K`-type diagram, Casselman–Miličić asymptotics, Cowling–Haagerup–Howe, Furstenberg's lemma, Dauns–Hofmann, Effros–Ruan operator space duality, Margulis superrigidity, Bass–Milnor–Serre congruence subgroup property, Jordan's theorem on finite subgroups of `U(k)`, and Runde–Spronk amenability) are documented transparently in [`AUDIT_NOTES.md`](AUDIT_NOTES.md) and [`formalization.yaml`](formalization.yaml).

## 5. How This Release Was Checked

- **Cold build & axiom audit:** `bash scripts/check.sh` on Lean `v4.35.0` (`2,872` jobs, `0` errors, `0` warnings, `AUDIT.md` exact match); `lake env lean PrintAxioms.lean` confirms the 7 inspected companion declarations in `Rsw084` (and `Rsw084Registry.thm_measure_tensor_additivity`) depend strictly on `[propext, Classical.choice, Quot.sound]`.
- **Independent whole-library kernel replay (`7/7`):** `scripts/kernel_replay.sh` (`36,965` exported records, `420/420` safe names, `0` skipped) accepted by `leanchecker --from-export`, `leanchecker-paranoid --from-export`, `lean4lean --import` (`36,962`), toolchain `nanoda` (`38,739`), `con-leche --verified` (`36,965`), `con-ron --verified` (`36,965`), plus standalone `nanoda 0.4.32` (`38,739` declarations, `0` errors).
- **Sandboxed `lake comparator`:**
  - **`lean/comparator.json` (sole target `Rsw084Registry.thm_measure_tensor_additivity`, `RegistryChallenge` vs `RegistrySolution`):** Verified on `palomar/v2.03` (`76784734`) and carried over with `0`-byte non-comment diff (hosted `palomar-preflight` run `48106239423` + `con-ron` + `nanoda` `pass`).
  - **`comparator/comparator.json` (separate 20-declaration companion check, `comparator/Challenge.lean` vs `Rsw084`):** Verified separately on `palomar/v2.01` (`d3ba984`, identical under `0`-byte diff across `lean/Rsw084/` and `comparator/` through `v2.03` `7678473`) in standard mode, external `nanoda 0.4.32` mode, and `--paranoid` mode (all 6 kernels), alongside a mutated-definition negative control rejected with exit `1`.

Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
