/-
Copyright (c) 2026 Dave Goel.
Licensed under the Apache License, Version 2.0. See LICENSE and NOTICE.
-/
module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.Lie.Ideal
public import Mathlib.Algebra.Lie.Nilpotent
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.Analysis.Complex.Trigonometric
public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.Analysis.Normed.Module.DoubleDual
public import Mathlib.Analysis.Normed.Operator.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Data.Finsupp.Basic
public import Mathlib.Data.Nat.Factorial.Basic
public import Mathlib.Data.ZMod.Basic
public import Mathlib.GroupTheory.QuotientGroup.Defs
public import Mathlib.GroupTheory.Subgroup.Simple
public import Mathlib.LinearAlgebra.Matrix.SpecialLinearGroup
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.MeasureSpaceDef
public import Mathlib.Topology.Algebra.InfiniteSum.Defs
public import Mathlib.Topology.Connected.Basic
public import Mathlib.Topology.ContinuousMap.Algebra

/-!
# Standalone Challenge: Core Engines for Runde–Spronk–Wiersma (2026)

Self-contained Mathlib-only challenge (pure term-mode, zero tactic proof blocks) declaring seven
unconditional flagship theorems covering the analytical, algebraic, representation-theoretic,
and measure-theoretic engines of Theorems 1–3, Propositions 4, 3.3, 4.2, 4.3, 4.4, and Lemma B.1.
-/

@[expose] public section

namespace Rsw084Registry
open scoped BigOperators
open MeasureTheory

noncomputable def schurEmbed {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (k : ℕ) (f : H) : Fin k → Fin k → H :=
  fun i j => if i = j then (((Real.sqrt (k : ℝ))⁻¹ : ℝ) : ℂ) • f else 0
def pureTensor {H : Type} [SMul ℂ H] {k : ℕ}
    (ξ : Fin k → ℂ) (α : Fin k → H) : Fin k → Fin k → H :=
  fun i j => ξ i • α j
noncomputable def tensorInner {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {k : ℕ} (u v : Fin k → Fin k → H) : ℂ :=
  ∑ i : Fin k, ∑ j : Fin k, @inner ℂ H _ (u i j) (v i j)
noncomputable def tensorNormSq {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {k : ℕ} (u : Fin k → Fin k → H) : ℝ :=
  ∑ i : Fin k, ∑ j : Fin k, ‖u i j‖ ^ 2
noncomputable def schurAdjoint {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (k : ℕ) (ξ : Fin k → ℂ) (α : Fin k → H) : H :=
  (((Real.sqrt (k : ℝ))⁻¹ : ℝ) : ℂ) • ∑ i : Fin k, ξ i • α i
def pochhammerR (a : ℝ) (m : ℕ) : ℝ := ∏ j ∈ Finset.range m, (a + (j : ℝ))
noncomputable def hyp2F1Term (a b c z : ℝ) (m : ℕ) : ℝ :=
  (pochhammerR a m * pochhammerR b m) / (pochhammerR c m * (Nat.factorial m : ℝ)) * z ^ m
noncomputable def hyp2F1 (a b c z : ℝ) : ℝ := ∑' m : ℕ, hyp2F1Term a b c z m
noncomputable def phiFamilyA (n : ℕ) (t r : ℝ) : ℝ :=
  (Real.cosh r) ^ (-t) * hyp2F1 (t / 2) ((t + 1) / 2) ((n : ℝ) / 2) ((Real.tanh r) ^ 2)
noncomputable def phiFamilyB (n : ℕ) (α t r : ℝ) : ℝ :=
  (Real.cosh r) ^ (-t) * hyp2F1 ((t - |α|) / 2) ((t + |α|) / 2) (n : ℝ) ((Real.tanh r) ^ 2)
noncomputable def leadingConstA (n : ℕ) (t : ℝ) : ℝ :=
  (2 : ℝ) ^ t * hyp2F1 (t / 2) ((t + 1) / 2) ((n : ℝ) / 2) 1
noncomputable def leadingConstB (n : ℕ) (α t : ℝ) : ℝ :=
  (2 : ℝ) ^ t * hyp2F1 ((t - |α|) / 2) ((t + |α|) / 2) (n : ℝ) 1
noncomputable def scalarHermitianRatio (n : ℕ) (α t : ℝ) (p q : ℕ) : ℝ :=
  (pochhammerR ((t + α) / 2) p / pochhammerR ((2 * (n : ℝ) - t + α) / 2) p) *
  (pochhammerR ((t - α) / 2) q / pochhammerR ((2 * (n : ℝ) - t - α) / 2) q)
def kraljevicShift {k : ℕ} (p : Fin (k + 2) → ℝ) : ℝ :=
  ((k + 3 : ℕ) : ℝ) + ∑ j : Fin (k + 2), p j
def kraljevicDeleted {k : ℕ} (p : Fin (k + 2) → ℝ) (j : Fin (k + 2)) : ℝ :=
  2 * p j - 2 * ((j : ℕ) + 1 : ℝ) + kraljevicShift p
def kraljevicLattice {k : ℕ} (p : Fin (k + 2) → ℝ) : Set ℝ :=
  {x : ℝ | ∃ m : ℤ, x = kraljevicDeleted p 0 + 2 * (m : ℝ)}
def kraljevicUndeleted {k : ℕ} (p : Fin (k + 2) → ℝ) : Set ℝ :=
  kraljevicLattice p \ Set.range (kraljevicDeleted p)
noncomputable def centralChar (n : ℕ) (α : ℝ) : ℂ :=
  Complex.exp (2 * Real.pi * Complex.I * (α : ℂ) / ((n + 1 : ℕ) : ℂ))
abbrev SL3Z : Type := Matrix.SpecialLinearGroup (Fin 3) ℤ
def sl3ZCongruence (ℓ : ℕ) : Subgroup SL3Z :=
  (Matrix.SpecialLinearGroup.map (Int.castRingHom (ZMod ℓ))).ker
noncomputable def sl3ZCongruenceDiag (ℓ : ℕ) (g h : SL3Z) : ℂ :=
  @ite ℂ (g⁻¹ * h ∈ sl3ZCongruence ℓ) (Classical.propDecidable _) 1 0
def lieBracketSpan (R L : Type) [CommRing R] [LieRing L] [LieAlgebra R L] (A B : Set L) : Submodule R L :=
  Submodule.span R {z : L | ∃ x ∈ A, ∃ y ∈ B, z = ⁅x, y⁆}

/-! ### Seven Unconditional Flagship Theorems -/

/-- Theorem 2 (Steps 2–3): Bolzano–Weierstrass diagonal exclusion (`dist ≥ 1/2`), Goursat's
isomorphism for finite simple quotients `|G/N| > |G/K|`, and exact Schur-orthogonality
isometric-embedding `1/k` decay. -/
theorem thm_discrete_diagonal_and_goursat_schur :
    (∀ (r : ℕ) (u v : Fin r → ℕ → ℂ) (M : ℝ),
      (∀ j n, ‖u j n‖ ≤ M) → (∀ j n, ‖v j n‖ ≤ M) →
      ∀ ε : ℝ, 0 < ε → ε < 1 / 2 →
        ∃ n m : ℕ, ε < ‖(if n = m then (1 : ℂ) else 0) - ∑ j : Fin r, u j n * v j m‖) ∧
    (∀ {G : Type} [Group G] (N K : Subgroup G) [N.Normal] [K.Normal]
      [IsSimpleGroup (G ⧸ N)] [Fintype (G ⧸ N)] [Fintype (G ⧸ K)],
      Fintype.card (G ⧸ K) < Fintype.card (G ⧸ N) →
      Nonempty ((G ⧸ (N ⊓ K)) ≃* (G ⧸ N) × (G ⧸ K))) ∧
    (∀ {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] (k : ℕ), 0 < k →
      (∀ f : H, tensorNormSq (schurEmbed k f) = ‖f‖ ^ 2) ∧
      (∀ (ξ : Fin k → ℂ) (α : Fin k → H),
        (∑ i : Fin k, ‖ξ i‖ ^ 2 = 1) → (∑ i : Fin k, ‖α i‖ ^ 2 = 1) →
        (∀ f : H, @inner ℂ H _ f (schurAdjoint k ξ α) = tensorInner (schurEmbed k f) (pureTensor ξ α)) ∧
        ‖schurAdjoint k ξ α‖ ≤ (Real.sqrt (k : ℝ))⁻¹) ∧
      (∀ (ξ ζ : Fin k → ℂ) (α β : Fin k → H),
        (∑ i : Fin k, ‖ξ i‖ ^ 2 = 1) → (∑ i : Fin k, ‖α i‖ ^ 2 = 1) →
        (∑ i : Fin k, ‖ζ i‖ ^ 2 = 1) → (∑ i : Fin k, ‖β i‖ ^ 2 = 1) →
        ‖@inner ℂ H _ (schurAdjoint k ξ α) (schurAdjoint k ζ β)‖ ≤ ((k : ℝ))⁻¹)) :=
  sorry

/-- Theorem 2 (Step 4): Orthogonal central-projection `ℓ¹`-summability `∑_n ‖φ ∘ E_n‖ ≤ ‖φ‖`
and `c_0`-vanishing under finite-multiplicity `1/k_σ` decay. -/
theorem thm_discrete_orth_l1_and_c0 :
    (∀ {X : Type} [NormedAddCommGroup X] [NormedSpace ℂ X] (E : ℕ → X →L[ℂ] X),
      (∀ (N : ℕ) (x : Fin N → X), (∀ i, ‖x i‖ ≤ 1) → ‖∑ i : Fin N, E i (x i)‖ ≤ 1) →
      ∀ φ : StrongDual ℂ X, Summable (fun n => ‖φ.comp (E n)‖) ∧ (∑' n, ‖φ.comp (E n)‖) ≤ ‖φ‖) ∧
    (∀ {SigmaFd : Type} (dimFd : SigmaFd → ℕ) (ρ : SigmaFd → ℝ) (C : ℝ),
      (∀ σ, 0 < dimFd σ) → (∀ K : ℕ, Set.Finite {σ : SigmaFd | dimFd σ ≤ K}) →
      (∀ σ, 0 ≤ ρ σ) → (∀ σ, ρ σ ≤ C / (dimFd σ : ℝ)) →
      Filter.Tendsto ρ Filter.cofinite (nhds 0)) :=
  sorry

/-- Proposition 4.2 (Appendix A, Step 3): Kraljević step-2 edge-lattice spectral gap `ν ≤ n - 1`
(`t = n - ν ≥ 1`) for every non-scalar `p ∈ ℝ^{n-1}` (`n ≥ 3`), and complete scalar `c_{p,q}`
positivity and pole/non-pole non-unitarity for `|α| > t`. -/
theorem thm_kraljevic_nonscalar_and_scalar_gap :
    (∀ {k : ℕ} (p : Fin (k + 2) → ℝ),
      Antitone p →
      (∀ i j : Fin (k + 2), ∃ z : ℤ, p i - p j = (z : ℝ)) →
      (∃ r : Fin (k + 1), 1 ≤ p r.castSucc - p r.succ) →
      StrictAnti (kraljevicDeleted p) ∧
      (∀ j : Fin (k + 2), kraljevicDeleted p j ∈ kraljevicLattice p) ∧
      (∃ r : Fin (k + 1),
        4 ≤ kraljevicDeleted p r.castSucc - kraljevicDeleted p r.succ ∧
        kraljevicDeleted p r.castSucc - 2 ∈ kraljevicUndeleted p) ∧
      (∀ ν : ℝ, 0 < ν →
        (∀ x ∈ kraljevicUndeleted p, ¬ (-ν < x ∧ x < ν)) →
        ν ≤ ((k + 2 : ℕ) : ℝ) ∧ 1 ≤ ((k + 3 : ℕ) : ℝ) - ν)) ∧
    (∀ (n : ℕ), 2 ≤ n → ∀ (t : ℝ), 0 ≤ t → t < 1 / 4 →
      (∀ α : ℝ, |α| < t → ∀ p q : ℕ, 0 < scalarHermitianRatio n α t p q) ∧
      (∀ α : ℝ, t < |α| → |α| < 2 * (n : ℝ) - t →
        scalarHermitianRatio n α t 1 0 < 0 ∨ scalarHermitianRatio n α t 0 1 < 0) ∧
      (∀ α : ℝ, ∀ m : ℕ, |α| = 2 * (n : ℝ) - t + 2 * (m : ℝ) →
        ((2 * (n : ℝ) - t - |α|) / 2 + (m : ℝ)) = 0 ∧
        (∀ j : ℕ, j ≤ m → (t - |α|) / 2 + (j : ℝ) ≤ -((n : ℝ) - t) ∧ -((n : ℝ) - t) < 0) ∧
        (((t - |α|) / 2 + ((m + 1 : ℕ) : ℝ)) /
          ((2 * (n : ℝ) - t - |α|) / 2 + ((m + 1 : ℕ) : ℝ))) = 1 - ((n : ℝ) - t) ∧
        1 - ((n : ℝ) - t) < -(3 / 4 : ℝ)) ∧
      (∀ α : ℝ, 2 * (n : ℝ) - t ≤ |α| → (∀ m : ℕ, |α| ≠ 2 * (n : ℝ) - t + 2 * (m : ℝ)) →
        ∃ j₀ : ℕ, 1 ≤ j₀ ∧
          0 < 2 * (n : ℝ) - t - |α| + 2 * (j₀ : ℝ) ∧
          2 * (n : ℝ) - t - |α| + 2 * (j₀ : ℝ) < 2 ∧
          t - |α| + 2 * (j₀ : ℝ) < -(3 / 2 : ℝ) ∧
          ∀ j : ℕ, j < j₀ → 2 * (n : ℝ) - t - |α| + 2 * (j : ℝ) < 0)) :=
  sorry

/-- Proposition 4.2(2)–(3): Hypergeometric spherical function positivity `φ(r) ≥ (cosh r)^{-t} ≥ e^{-tr} > 0`,
uniform upper bound, and quantitative exponential asymptotics for Families A (`Spin(n, 1)`) and
B (`SU~(n, 1)`), together with central-character arc injectivity on `(-1/4, 1/4)`. -/
theorem thm_hypergeometric_positivity_and_asymptotics :
    (∀ (n : ℕ), 3 ≤ n → ∀ (δ t : ℝ), δ < 1 / 4 → 0 ≤ t → t ≤ δ →
      (∀ r : ℝ, 0 ≤ r →
        Real.exp (-t * r) ≤ (Real.cosh r) ^ (-t) ∧
        (Real.cosh r) ^ (-t) ≤ phiFamilyA n t r ∧
        0 < phiFamilyA n t r ∧
        Real.exp (t * r) * phiFamilyA n t r ≤ leadingConstA n t) ∧
      0 < leadingConstA n t ∧
      Filter.Tendsto (fun r => Real.exp (t * r) * phiFamilyA n t r) Filter.atTop (nhds (leadingConstA n t)) ∧
      ∃ C : ℝ, 0 ≤ C ∧ ∀ r : ℝ, 0 ≤ r →
        |phiFamilyA n t r - leadingConstA n t * Real.exp (-t * r)| ≤
          C * Real.exp (-(t + min 2 (((n : ℝ) - 1) - 2 * δ)) * r)) ∧
    (∀ (n : ℕ), 1 ≤ n → ∀ (δ α t : ℝ), δ < 1 / 4 → |α| ≤ t → t ≤ δ →
      (∀ r : ℝ, 0 ≤ r →
        Real.exp (-t * r) ≤ (Real.cosh r) ^ (-t) ∧
        (Real.cosh r) ^ (-t) ≤ phiFamilyB n α t r ∧
        0 < phiFamilyB n α t r ∧
        Real.exp (t * r) * phiFamilyB n α t r ≤ leadingConstB n α t) ∧
      0 < leadingConstB n α t ∧
      Filter.Tendsto (fun r => Real.exp (t * r) * phiFamilyB n α t r) Filter.atTop (nhds (leadingConstB n α t)) ∧
      ∃ C : ℝ, 0 ≤ C ∧ ∀ r : ℝ, 0 ≤ r →
        |phiFamilyB n α t r - leadingConstB n α t * Real.exp (-t * r)| ≤
          C * Real.exp (-(t + min 2 (2 * (n : ℝ) - 2 * δ)) * r)) ∧
    (∀ (n : ℕ), 1 ≤ n →
      (∀ α₁ α₂ : ℝ, |α₁| < 1 / 4 → |α₂| < 1 / 4 → centralChar n α₁ = centralChar n α₂ → α₁ = α₂) ∧
      (∀ δ α α' : ℝ, 0 < δ → δ < 1 / 4 → δ ≤ |α| → |α| < 1 / 2 → |α'| < δ →
        centralChar n α ≠ centralChar n α')) :=
  sorry

/-- Proposition 4.3 (`prop:additivity`): Exact measure-theoretic tensor-product additivity modulo `F_k`.
When `t₁ + t₂ ≥ δ`, `ν(Ico a δ) = 0`; when `a ≤ t₁ + t₂ < δ`, `ν` concentrates on `{t₁ + t₂}`
with mass `Cw / c(t₁ + t₂)`. -/
theorem thm_measure_tensor_additivity
    (k : ℕ) (hk : 0 < k) (a δ t₁ t₂ Cw B D M γ : ℝ)
    (hδ : 0 < δ) (hδ1 : δ < 1) (ha : 0 ≤ a) (haδ : a < δ)
    (ht₁ : 0 < t₁) (ht₂ : 0 < t₂) (hγ : δ < γ) (hB : 0 ≤ B) (hD : 0 ≤ D) (hM : 0 ≤ M)
    (φ : ℝ → ℝ → ℝ) (c : ℝ → ℝ) (ψ R : ℝ → ℝ)
    (ν : Measure ℝ) [IsFiniteMeasure ν]
    (hφ_meas : ∀ r, 0 ≤ r → Measurable (fun t => φ t r))
    (hφ_lb : ∀ t ∈ Set.Ico a δ, ∀ r, 0 ≤ r → Real.exp (-t * r) ≤ φ t r)
    (hφ_ub : ∀ t ∈ Set.Ico a δ, ∀ r, 0 ≤ r → Real.exp (t * r) * φ t r ≤ M)
    (hφ_lim : ∀ t ∈ Set.Ico a δ,
      Filter.Tendsto (fun r => Real.exp (t * r) * φ t r) Filter.atTop (nhds (c t)))
    (hc_pos : ∀ t ∈ Set.Ico a δ, 0 < c t)
    (hφ_err : ∀ t ∈ Set.Ico a δ, ∃ C₁ : ℝ, 0 ≤ C₁ ∧ ∀ r, 0 ≤ r →
      |φ t r - c t * Real.exp (-t * r)| ≤ C₁ * Real.exp (-(t + γ) * r))
    (hR : ∀ r, 0 ≤ r → |R r| ≤ B * (1 + r) ^ ((k : ℝ)⁻¹) * Real.exp (-δ * r))
    (hψ_decomp : ∀ r, 0 ≤ r → ψ r = (∫ t in Set.Ico a δ, φ t r ∂ν) + R r)
    (hψ_asymp : ∀ r, 0 ≤ r →
      |ψ r - Cw * Real.exp (-(t₁ + t₂) * r)| ≤ D * Real.exp (-(t₁ + t₂ + 1) * r)) :
    (δ ≤ t₁ + t₂ → ν (Set.Ico a δ) = 0) ∧
    (a ≤ t₁ + t₂ → t₁ + t₂ < δ →
      ν (Set.Ico a (t₁ + t₂)) = 0 ∧
      (ν {t₁ + t₂}).toReal = Cw / c (t₁ + t₂) ∧
      ν (Set.Ioo (t₁ + t₂) δ) = 0) :=
  sorry

/-- Propositions 3.3, 4.4, & Lemma B.1: Connected-space ideal-splitting non-inner derivation,
radical Lie ideal `n₁ = [s₁, n₁] ⊔ [n₁, n₁]` with nilpotent vanishing, and Weil metaplectic
weight sums `W_d = d²/2` and `W_e = e(e+1)/2`. -/
theorem thm_connected_derivation_and_radical_ideal :
    (∀ {G : Type} [TopologicalSpace G] [ConnectedSpace G]
      (A : Subalgebra ℂ C(G, ℂ)) (I : Submodule ℂ C(G, ℂ)) (B : Subalgebra ℂ C(G, ℂ))
      (p1 p2 : C(G, ℂ) → C(G, ℂ)),
      (∀ f ∈ I, f ∈ A) → (∀ f ∈ B, f ∈ A) →
      (∀ a ∈ A, ∀ f ∈ I, a * f ∈ I) →
      (∀ f, f ∈ I → f ∈ B → f = 0) →
      (∃ f ∈ I, f ≠ 0) →
      (∀ a ∈ A, p1 a ∈ I) → (∀ a ∈ A, p2 a ∈ B) →
      (∀ a ∈ A, p1 a + p2 a = a) → (∀ u ∈ I, p1 u = u) → (∀ u ∈ I, p2 u = 0) →
      (∀ a₁ ∈ A, ∀ a₂ ∈ A, p1 (a₁ * a₂) = a₁ * p1 a₂ + p1 a₁ * p2 a₂) ∧
      ¬ ∃ x : C(G, ℂ), x ∈ I ∧ ∀ a ∈ A, p1 a = a * x - x * p2 a) ∧
    (∀ {R L : Type} [CommRing R] [LieRing L] [LieAlgebra R L]
      (r : LieIdeal R L) (s₁ s : LieSubalgebra R L),
      (∀ x : L, ∃ a ∈ r, ∃ b ∈ s, x = a + b) →
      (∀ x ∈ s, ∀ y ∈ s₁, ⁅x, y⁆ ∈ s₁) →
      (∀ x ∈ s₁, ∀ a ∈ r,
        ⁅x, a⁆ ∈ lieBracketSpan R L (s₁ : Set L) (lieBracketSpan R L (s₁ : Set L) (r : Set L) : Set L)) →
      let n₁ : LieIdeal R L := LieSubmodule.lieSpan R L (lieBracketSpan R L (s₁ : Set L) (r : Set L) : Set L)
      (n₁ : Set L) = ((lieBracketSpan R L (s₁ : Set L) (n₁ : Set L) ⊔ lieBracketSpan R L (n₁ : Set L) (n₁ : Set L) : Submodule R L) : Set L) ∧
      (LieModule.IsNilpotent n₁ n₁ → (∀ x ∈ s₁, ∀ u ∈ n₁, ⁅x, u⁆ = 0) → n₁ = ⊥)) ∧
    (∀ d : ℕ, ∑ j ∈ Finset.range d, ((2 * j + 1 : ℕ) : ℝ) / 2 = (d : ℝ) ^ 2 / 2) ∧
    (∀ e : ℕ, ∑ j ∈ Finset.range e, ((j + 1 : ℕ) : ℝ) = (e : ℝ) * ((e : ℝ) + 1) / 2) :=
  sorry

/-- Theorem 3(1) & Proposition 4: Fubini predual slice equivalence and concrete `SL(3, ℤ)`
principal congruence subgroup divisibility order, lcm cofinality, and exact coset-constant
diagonal commutation. -/
theorem thm_fubini_and_sl3z_congruence :
    (∀ {C : Type} [NormedAddCommGroup C] [NormedSpace ℂ C]
      (Φ : StrongDual ℂ C →L[ℂ] StrongDual ℂ C →L[ℂ] ℂ),
      ((∀ u : StrongDual ℂ C, ∃ x : C, ∀ v : StrongDual ℂ C, Φ u v = v x) ∧
       (∀ v : StrongDual ℂ C, ∃ y : C, ∀ u : StrongDual ℂ C, Φ u v = u y)) ↔
      ((∀ u : StrongDual ℂ C, Φ u ∈ Set.range (NormedSpace.inclusionInDoubleDual ℂ C)) ∧
       (∀ v : StrongDual ℂ C,
         (ContinuousLinearMap.flip Φ) v ∈ Set.range (NormedSpace.inclusionInDoubleDual ℂ C)))) ∧
    (∀ {ℓ₁ ℓ₂ : ℕ}, ℓ₁ ∣ ℓ₂ → sl3ZCongruence ℓ₂ ≤ sl3ZCongruence ℓ₁) ∧
    (∀ (L : Finset ℕ), (∀ m ∈ L, 0 < m) →
      ∃ ℓ₀ : ℕ, 0 < ℓ₀ ∧ ∀ ℓ : ℕ, ℓ₀ ∣ ℓ → ∀ m ∈ L, sl3ZCongruence ℓ ≤ sl3ZCongruence m) ∧
    (∀ (ℓ₀ ℓ : ℕ), ℓ₀ ∣ ℓ → ∀ (u : SL3Z → ℂ),
      (∀ g : SL3Z, ∀ h ∈ sl3ZCongruence ℓ₀, u (g * h) = u g) →
      (∀ g : SL3Z, sl3ZCongruenceDiag ℓ g g = 1) ∧
      (∀ g h : SL3Z, u g * sl3ZCongruenceDiag ℓ g h = sl3ZCongruenceDiag ℓ g h * u h)) :=
  sorry

end Rsw084Registry
