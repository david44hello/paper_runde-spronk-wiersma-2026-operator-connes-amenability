# Audit Notes — Runde–Spronk–Wiersma (2026) Formalization (`Rsw084`)

## Paper Source
- Preprint: *Runde, Spronk, and Wiersma's (2026) connected-group and tensor-product problems for Fourier–Stieltjes algebras have negative answers*, version `1.01` (`rsw_084_v1.01_0b578fbd.pdf`, MD5 `0b578fbd54b5f9e91b9e122a3a2799ca`; TeX `rsw_084_v1.01.tex`, MD5 `940e86e2f202cd0b1d16d61327ad2841`).

## Formalization Scope and External Mathematical Bridges
All formalized theorems in `Rsw084` and `RegistrySolution` depend strictly on Lean's three standard
kernel foundations (`propext`, `Classical.choice`, `Quot.sound`) with zero custom axioms.

Because Mathlib (`v4.35.0`) does not yet contain full locally compact group `C*`-algebras,
Fourier–Stieltjes algebras `B(G) = C*(G)*`, Effros–Ruan operator space projective tensor products,
or deep structure/classification theorems of semisimple Lie groups and arithmetic lattices, the
formalization is structured into two transparent layers:

1. **Unconditional pure-Mathlib core engines** (the sole target
   `Rsw084Registry.thm_measure_tensor_additivity` selected by `lean/comparator.json` in
   `RegistryChallenge.lean`, together with the concrete companion library components of
   `Rsw084/Paper/Statements.lean` checked separately via `comparator/comparator.json`):
   - Bolzano–Weierstrass diagonal exclusion (`dist ≥ 1/2`), Goursat's isomorphism for finite simple
     quotients `|G/N| > |G/K|`, exact Hilbert-space Schur-orthogonality `1/k` decay, orthogonal
     central-projection `ℓ¹`-summability, and finite-multiplicity `c_0`-vanishing (Theorem 2, Steps 2–4);
   - Kraljević step-2 edge-lattice spectral gap `t = n - ν ≥ 1` for all non-scalar parameters
     `p ∈ ℝ^{n-1}` (`n ≥ 3`), complete scalar `c_{p,q}(α, ν)` positivity and pole/non-pole
     non-unitarity for `|α| > t`, exact `{}_2F_1` hypergeometric
     spherical positivity `φ(r) ≥ (cosh r)^{-t} ≥ e^{-tr} > 0` and quantitative exponential
     asymptotics `O(e^{-(t+γ)r})` for Families A and B, and central-character arc injectivity
     (Proposition 4.2, Appendix A);
   - Exact measure-theoretic tensor-product additivity modulo `O((1 + r)^{1/k} e^{-δr})` via
     Bochner integration and dominated convergence on finite Borel measures (Proposition 4.3);
   - Connected-space ideal-splitting non-inner derivation (Proposition 3.3), radical-commutator
     Lie ideal `n₁ = [s₁, n₁] ⊔ [n₁, n₁]` (Lemma B.1), second-center non-triviality and Weil
     metaplectic weight sums `W_d = d²/2`, `W_e = e(e+1)/2` (Proposition 4.4), Lie-lift uniqueness
     and inverse-limit centralizing (Lemma 3.1), non-Lie Mautner contracting invariance, Lie ideal,
     and compact-kernel intersection (Lemma 3.2), and commutation homomorphism + additive quotient
     derivation (Lemmas/Propositions 2.1, 2.2, 4.5);
   - Fubini predual slice equivalence, discrete/compact/abelian norm-1 diagonal identities
     (Theorem 3(1), 3(3)), and concrete `SL(3, ℤ)` principal congruence subgroups `Γ(ℓ)` with
     divisibility order, `lcm` cofinality, and exact coset-constant diagonal commutation (Proposition 4).

2. **Non-vacuous structural envelopes** (in `Rsw084/Defs/` and `Rsw084/Paper/Statements.lean`,
   each paired with an explicit proved non-vacuity witness theorem):
   - `DiscreteCswSystem` (bridging Theorem 2 Steps 1–4 to `C_{σ,w} ⊃neq C* ⊗_min C*`; classical
     inputs for `SL(d, ℤ)` ($d ≥ 3$): Kazhdan property (T) [BHV08], Margulis superrigidity [Mar91],
     Jordan's theorem on finite subgroups of `U(k)`, and residual simplicity of `PSL(d, p)`);
   - `Sl3zObstructionSystem` (bridging Proposition 4 to `K_fd`; classical inputs: Margulis
     superrigidity [Mar91], Bass–Milnor–Serre congruence subgroup property [BMS67]);
   - `ConnectedIdealSplitting` & `AdditiveQuotientData` (bridging Theorem 1 to all connected
     locally compact groups; classical inputs: Gleason–Montgomery–Zippin–Yamabe structure theorem
     [MZ55], Levi's theorem, Iwasawa's theorem [Iwa49], Langlands classification [Col85],
     Casselman–Miličić asymptotics [CM82], Kraljević's `K`-type diagram [Kra73], Cowling–Haagerup–Howe
     [CHH88], Furstenberg's lemma [Zim84], Dauns–Hofmann [Ped79], and Runde–Spronk [RS04]);
   - `DualBanachAlg` & `DualUnitalBimodule` (bridging Theorem 3(2) Operator Johnson Criterion to
     Effros–Ruan operator spaces [ER00]).

## Route Differences
- In `thm_2_discrete` (Step 2), the formal proof establishes the sharper uniform diagonal exclusion
  threshold `1/2` (which immediately implies the paper's `1/4` threshold).
- In `prop_4_2_slow_dual` (Part 2), the quantitative remainder `O(e^{-(t+γ)r})` for `{}_2F_1` is
  proved directly from termwise bounds on the hypergeometric power series at `z = tanh² r = 1 - sech² r`
  using `1 - (1 - ε)^m ≤ min(1, m ε)` and elementary tail comparison against `m^{-(1 + ρ - t)}`.
