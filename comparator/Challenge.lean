/-
Copyright (c) 2026 Dave Goel.
Licensed under the Apache License, Version 2.0. See LICENSE and NOTICE.
-/
module

public import Mathlib.Algebra.Algebra.Basic
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.Lie.Ideal
public import Mathlib.Algebra.Lie.Nilpotent
public import Mathlib.Algebra.Lie.Prod
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.Analysis.Complex.Trigonometric
public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.Analysis.Normed.Module.DoubleDual
public import Mathlib.Analysis.Normed.Operator.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Data.Finset.Basic
public import Mathlib.Data.Finsupp.Basic
public import Mathlib.Data.Nat.Factorial.Basic
public import Mathlib.Data.ZMod.Basic
public import Mathlib.GroupTheory.QuotientGroup.Defs
public import Mathlib.GroupTheory.Subgroup.Simple
public import Mathlib.LinearAlgebra.Matrix.SpecialLinearGroup
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.MeasureSpaceDef
public import Mathlib.RingTheory.Ideal.Quotient.Basic
public import Mathlib.Topology.Algebra.Group.Basic
public import Mathlib.Topology.Algebra.InfiniteSum.Defs
public import Mathlib.Topology.Connected.Basic
public import Mathlib.Topology.ContinuousMap.Algebra
public import Rsw084.Defs.DiscreteCsw
public import Rsw084.Defs.RankOneSlowDual
public import Rsw084.Defs.Derivations
public import Rsw084.Defs.VirtualDiagonals

/-!
# Full-Paper Comparator Challenge for Runde–Spronk–Wiersma (2026)

Minimal-mode comparator challenge importing only `Rsw084.Defs.*` and Mathlib, declaring all
fifteen numbered results of the paper and all five structure non-vacuity witnesses with open
(`sorry`) bodies.
-/

@[expose] public section

namespace Rsw084

open scoped BigOperators
open MeasureTheory

theorem lem_2_1_quotient {A E : Type} [CommRing A] [Algebra ℂ A]
    [AddCommGroup E] [Module ℂ E]
    (I : Ideal A)
    (lmulQ : (A ⧸ I) → E → E) (rmulQ : E → (A ⧸ I) → E)
    (D : (A ⧸ I) →ₗ[ℂ] E) :
    let q : A →ₐ[ℂ] (A ⧸ I) := Ideal.Quotient.mkₐ ℂ I
    (Function.Surjective q) ∧
    (IsBimoduleDerivation lmulQ rmulQ D →
      IsBimoduleDerivation (fun a e => lmulQ (q a) e) (fun e a => rmulQ e (q a)) (D.comp q.toLinearMap)) ∧
    (IsInnerBimoduleDerivation (fun a e => lmulQ (q a) e) (fun e a => rmulQ e (q a)) (D.comp q.toLinearMap) →
      IsInnerBimoduleDerivation lmulQ rmulQ D) ∧
    (∀ Dself : (A ⧸ I) →ₗ[ℂ] (A ⧸ I),
      IsInnerBimoduleDerivation (fun a b => a * b) (fun b a => b * a) Dself → Dself = 0) :=
  sorry

theorem prop_2_2_sl2r
    {Q : Type} [CommRing Q] [Algebra ℂ Q] [TopologicalSpace Q] [T2Space Q]
    [ContinuousAdd Q] [ContinuousSMul ℂ Q]
    (hL : ∀ a : Q, Continuous (fun b => a * b))
    (hR : ∀ b : Q, Continuous (fun a => a * b))
    (D : Q →ₗ[ℂ] Q) (hD : Continuous D)
    (V : ℝ → Submodule ℂ Q)
    (hDV : ∀ s, 0 < s → s ≤ 1 → ∀ u ∈ V s, D u = ((1 - s : ℝ) : ℂ) • u)
    (hRepka_gt : ∀ s₁ s₂, 0 < s₁ → s₁ ≤ 1 → 0 < s₂ → s₂ ≤ 1 → 1 < s₁ + s₂ →
      ∀ u ∈ V s₁, ∀ v ∈ V s₂, u * v ∈ V (s₁ + s₂ - 1))
    (hRepka_le : ∀ s₁ s₂, 0 < s₁ → s₁ ≤ 1 → 0 < s₂ → s₂ ≤ 1 → s₁ + s₂ ≤ 1 →
      ∀ u ∈ V s₁, ∀ v ∈ V s₂, u * v = 0)
    (hdense : Dense (↑(⨆ s ∈ Set.Ioc (0 : ℝ) 1, V s) : Set Q))
    (hnontriv : ∃ s, 0 < s ∧ s < 1 ∧ ∃ u ∈ V s, u ≠ 0) :
    IsBimoduleDerivation (fun a b : Q => a * b) (fun b a : Q => b * a) D ∧
    D ≠ 0 ∧
    ¬ IsInnerBimoduleDerivation (fun a b : Q => a * b) (fun b a : Q => b * a) D :=
  sorry

theorem lem_3_1_levi_lift :
    (∀ (R k s : Type) [CommRing R] [LieRing k] [LieAlgebra R k] [LieRing s] [LieAlgebra R s],
      (∀ φ : s →ₗ⁅R⁆ k, φ = 0) →
      ∀ σ : s →ₗ⁅R⁆ (k × s), (∀ x : s, (σ x).2 = x) → ∀ x : s, σ x = (0, x)) ∧
    (∀ {I : Type} [Preorder I] (G : I → Type) [∀ i, Group (G i)]
      (L S : Type) [Group L] [Group S]
      (π : ∀ {i j : I}, i ≤ j → G j →* G i)
      (p : ∀ i : I, G i →* L),
      (∀ {i j : I} (h : i ≤ j) (x : G j), p i (π h x) = p j x) →
      ∀ (γL : S →* L) (γ : ∀ i : I, S →* G i),
      (∀ i x, p i (γ i x) = γL x) →
      (∀ i (σ : S →* G i), (∀ x, p i (σ x) = γL x) → σ = γ i) →
      (∀ i (x : S) (k : G i), p i k = 1 → γ i x * k = k * γ i x) →
      (∀ {i j : I} (h : i ≤ j) (x : S), π h (γ j x) = γ i x) ∧
      (∀ (x : S) (k : ∀ i, G i), (∀ i, p i (k i) = 1) → ∀ i, γ i x * k i = k i * γ i x)) :=
  sorry

theorem lem_3_2_mautner :
    (∀ {G H : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
      [NormedAddCommGroup H] [InnerProductSpace ℂ H]
      (π : G →* (H ≃ₗᵢ[ℂ] H)),
      (∀ w : H, Continuous (fun g : G => π g w)) →
      ∀ (S : Subgroup G) (v : H), (∀ s ∈ S, π s v = v) →
      IsClosed {g : G | π g v = v} ∧
      ∀ (x : G) {ι : Type} (F : Filter ι) [Filter.NeBot F] (s : ι → G),
        (∀ i, s i ∈ S) →
        Filter.Tendsto (fun i => s i * x * (s i)⁻¹) F (nhds 1) →
        π x v = v) ∧
    (∀ {R L : Type} [CommRing R] [LieRing L] [LieAlgebra R L]
      (r : LieIdeal R L) (s₁ s' : LieSubalgebra R L),
      (∀ x : L, ∃ a ∈ r, ∃ b ∈ s₁, ∃ c ∈ s', x = a + b + c) →
      (∀ a ∈ r, ∃ a₀ ∈ r, ∃ aPlus ∈ lieBracketSpan R L (s₁ : Set L) (r : Set L),
        (∀ b ∈ s₁, ⁅b, a₀⁆ = 0) ∧ a = a₀ + aPlus) →
      (∀ b ∈ s₁, ∀ c ∈ s', ⁅c, b⁆ = 0) →
      let n : LieSubalgebra R L :=
        LieSubalgebra.lieSpan R L ((s₁ : Set L) ∪ (lieBracketSpan R L (s₁ : Set L) (r : Set L) : Set L))
      ∀ x : L, ∀ y ∈ n, ⁅x, y⁆ ∈ n) ∧
    (∀ {G I : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [T2Space G]
      [Nonempty I]
      (M : Set G), IsClosed M →
      ∀ (K : I → Set G), (∀ i, IsCompact (K i)) →
      (∀ i, (1 : G) ∈ K i) →
      (∀ i j, ∃ k, K k ⊆ K i ∩ K j) →
      (⋂ i, K i) = {1} →
      (⋂ i, {g : G | ∃ m ∈ M, ∃ k ∈ K i, g = m * k}) = M) :=
  sorry

theorem prop_3_3_case1 {G : Type} [TopologicalSpace G] [ConnectedSpace G]
    (S : ConnectedIdealSplitting G) :
    (∀ a₁ ∈ S.A, ∀ a₂ ∈ S.A,
      S.p1 (a₁ * a₂) = a₁ * S.p1 a₂ + S.p1 a₁ * S.p2 a₂) ∧
    ¬ ∃ x : C(G, ℂ), x ∈ S.I ∧ ∀ a ∈ S.A, S.p1 a = a * x - x * S.p2 a :=
  sorry

theorem lem_4_1_Fk :
    (∀ {ι : Type} (s : Finset ι) (d m r : ι → ℕ) (p : ι → ℝ) (Ξ : ℝ),
      0 ≤ Ξ → (∀ i ∈ s, r i ≤ m i) → (∀ i ∈ s, 0 ≤ p i) →
      Ξ * (∑ i ∈ s, Real.sqrt ((d i : ℝ) * (r i : ℝ)) * p i) ^ 2 ≤
        (∑ i ∈ s, (m i : ℝ) * (d i : ℝ)) * Ξ * (∑ i ∈ s, p i ^ 2)) ∧
    (∀ (k : ℕ) (ρ C₀ d u r : ℝ), 0 < k → 0 ≤ C₀ → 0 ≤ d → 0 ≤ u → 0 ≤ r →
      u ^ k ≤ d ^ k * C₀ * (1 + r) * Real.exp (-ρ * r) →
      u ≤ d * C₀ ^ ((k : ℝ)⁻¹) * (1 + r) ^ ((k : ℝ)⁻¹) * Real.exp (-(ρ / (k : ℝ)) * r)) ∧
    (∀ (k : ℕ) (ρ t c M : ℝ), 0 < k → 0 < ρ → t < ρ / (k : ℝ) → 0 < c → 0 ≤ M →
      ∃ r : ℝ, 0 ≤ r ∧ M * (1 + r) ^ ((k : ℝ)⁻¹) * Real.exp (-(ρ / (k : ℝ)) * r) < c * Real.exp (-t * r)) :=
  sorry

theorem prop_4_2_slow_dual :
    (∀ {k : ℕ} (p : Fin (k + 2) → ℝ), IsNonScalarKraljevicParam p →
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
          ∀ j : ℕ, j < j₀ → 2 * (n : ℝ) - t - |α| + 2 * (j : ℝ) < 0)) ∧
    (∀ (n : ℕ), 3 ≤ n → ∀ (δ t : ℝ), δ < 1 / 4 → 0 ≤ t → t ≤ δ →
      (∀ m : ℕ, ∀ r : ℝ, 0 ≤ hyp2F1Term (t / 2) ((t + 1) / 2) ((n : ℝ) / 2) ((Real.tanh r) ^ 2) m) ∧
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
      (∀ m : ℕ, ∀ r : ℝ, 0 ≤ hyp2F1Term ((t - |α|) / 2) ((t + |α|) / 2) (n : ℝ) ((Real.tanh r) ^ 2) m) ∧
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
        centralChar n α ≠ centralChar n α')) ∧
    (∀ (t₁ t₂ c₁ c₂ : ℝ), 0 < c₁ → 0 < c₂ → ∀ (f : ℝ → ℝ),
      Filter.Tendsto (fun r => Real.exp (t₁ * r) * f r) Filter.atTop (nhds c₁) →
      Filter.Tendsto (fun r => Real.exp (t₂ * r) * f r) Filter.atTop (nhds c₂) →
      t₁ = t₂) :=
  sorry

theorem prop_4_3_additivity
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

theorem lem_b_1_n1 {R L : Type} [CommRing R] [LieRing L] [LieAlgebra R L]
    (r : LieIdeal R L) (s₁ s : LieSubalgebra R L)
    (hL : ∀ x : L, ∃ a ∈ r, ∃ b ∈ s, x = a + b)
    (hs₁_ideal : ∀ x ∈ s, ∀ y ∈ s₁, ⁅x, y⁆ ∈ s₁)
    (hs₁_idem : ∀ x ∈ s₁, ∀ a ∈ r,
      ⁅x, a⁆ ∈ lieBracketSpan R L (s₁ : Set L) (lieBracketSpan R L (s₁ : Set L) (r : Set L) : Set L)) :
    let n₁ : LieIdeal R L :=
      LieSubmodule.lieSpan R L (lieBracketSpan R L (s₁ : Set L) (r : Set L) : Set L)
    (n₁ : Set L) =
      ((lieBracketSpan R L (s₁ : Set L) (n₁ : Set L) ⊔
        lieBracketSpan R L (n₁ : Set L) (n₁ : Set L) : Submodule R L) : Set L) ∧
    (∀ N : LieIdeal R L, (∀ x : L, ∀ a ∈ r, ⁅x, a⁆ ∈ N) → n₁ ≤ N) ∧
    (LieModule.IsNilpotent n₁ n₁ →
      (∀ x ∈ s₁, ∀ u ∈ n₁, ⁅x, u⁆ = 0) → n₁ = ⊥) :=
  sorry

theorem prop_4_4_spectral_gap :
    (∀ {R L : Type} [CommRing R] [LieRing L] [LieAlgebra R L]
      (m : LieIdeal R L) (s₁ : LieSubalgebra R L),
      LieModule.IsNilpotent m m →
      m ≠ ⊥ →
      (m : Set L) =
        ((lieBracketSpan R L (s₁ : Set L) (m : Set L) ⊔
          lieBracketSpan R L (m : Set L) (m : Set L) : Submodule R L) : Set L) →
      (∀ x ∈ s₁, ∀ z : m, z ∈ lieCenter1 R m → ⁅x, (z : L)⁆ = 0) →
      ∃ x ∈ s₁, ∃ z : m, z ∈ lieCenter2 R m ∧ ⁅x, (z : L)⁆ ≠ 0) ∧
    (∀ d : ℕ, weilWeightSumOdd d = (d : ℝ) ^ 2 / 2 ∧ (1 ≤ d → (1 / 2 : ℝ) ≤ weilWeightSumOdd d)) ∧
    (∀ e : ℕ, weilWeightSumDual e = (e : ℝ) * ((e : ℝ) + 1) / 2 ∧ (1 ≤ e → (1 : ℝ) ≤ weilWeightSumDual e)) ∧
    (∀ (P : ℕ → Prop),
      P 0 →
      (∀ d : ℕ, 0 < d → (∀ d' < d, P d') → P d) →
      ∀ d : ℕ, P d) ∧
    (∀ (k k₀ : ℕ) (ρ : ℝ), 0 < k₀ → k₀ + 1 ≤ k → 1 ≤ ρ →
      2 * ρ < 2 * ((k : ℝ) / (k₀ : ℝ)) * ρ) :=
  sorry

theorem prop_4_5_case2 :
    (∀ {S G : Type} [Group S] [Group G] (γ : S →* G) (K : Subgroup G) [K.Normal],
      (∀ (x : S), ∀ k ∈ K, γ x * k = k * γ x) →
      ∀ (g : G), (∀ x : S, γ x * g * (γ x)⁻¹ * g⁻¹ ∈ K) →
      (∃ φ : S →* K, ∀ x : S, (φ x : G) = (γ x * g * (γ x)⁻¹ * g⁻¹)⁻¹) ∧
      ((∀ φ : S →* K, ∀ x : S, φ x = 1) → ∀ x : S, γ x * g = g * γ x)) ∧
    (∀ Q : AdditiveQuotientData,
      IsBimoduleDerivation (fun a b : Q.Q => a * b) (fun b a : Q.Q => b * a) Q.D ∧
      Q.D ≠ 0 ∧
      ¬ IsInnerBimoduleDerivation (fun a b : Q.Q => a * b) (fun b a : Q.Q => b * a) Q.D) :=
  sorry

theorem thm_1_connected {G : Type} [TopologicalSpace G] [ConnectedSpace G]
    (obs : NonAmenableConnectedObstruction G) :
    match obs with
    | .case1 S =>
        (∀ a₁ ∈ S.A, ∀ a₂ ∈ S.A,
          S.p1 (a₁ * a₂) = a₁ * S.p1 a₂ + S.p1 a₁ * S.p2 a₂) ∧
        ¬ ∃ x : C(G, ℂ), x ∈ S.I ∧ ∀ a ∈ S.A, S.p1 a = a * x - x * S.p2 a
    | .case2 Q =>
        IsBimoduleDerivation (fun a b : Q.Q => a * b) (fun b a : Q.Q => b * a) Q.D ∧
        Q.D ≠ 0 ∧
        ¬ IsInnerBimoduleDerivation (fun a b : Q.Q => a * b) (fun b a : Q.Q => b * a) Q.D :=
  sorry

theorem thm_2_discrete :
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
        ‖@inner ℂ H _ (schurAdjoint k ξ α) (schurAdjoint k ζ β)‖ ≤ ((k : ℝ))⁻¹)) ∧
    (∀ {X : Type} [NormedAddCommGroup X] [NormedSpace ℂ X]
      (E : ℕ → X →L[ℂ] X), HasOrthogonalBlockBound X E →
      ∀ φ : StrongDual ℂ X, Summable (fun n => ‖φ.comp (E n)‖) ∧ (∑' n, ‖φ.comp (E n)‖) ≤ ‖φ‖) ∧
    (∀ {SigmaFd : Type} (dimFd : SigmaFd → ℕ) (ρ : SigmaFd → ℝ) (C : ℝ),
      (∀ σ, 0 < dimFd σ) → (∀ K : ℕ, Set.Finite {σ : SigmaFd | dimFd σ ≤ K}) →
      (∀ σ, 0 ≤ ρ σ) → (∀ σ, ρ σ ≤ C / (dimFd σ : ℝ)) →
      Filter.Tendsto ρ Filter.cofinite (nhds 0)) ∧
    (∀ S : DiscreteCswSystem, S.aInCsw ∧ ¬ S.aInMinTensor) :=
  sorry

theorem thm_3_vdiag :
    (∀ {C : Type} [NormedAddCommGroup C] [NormedSpace ℂ C]
      (Φ : StrongDual ℂ C →L[ℂ] StrongDual ℂ C →L[ℂ] ℂ),
      IsSeparatelyWeakStarCont Φ ↔ InFubiniProduct Φ) ∧
    (∀ D : DualBanachAlg,
      (∃ M : StrongDual ℂ D.CB2σ, D.IsNormalVirtualDiagonal M) ↔
      (∃ e : D.A, (∀ a : D.A, e * a = a ∧ a * e = a) ∧
        ∀ (E : DualUnitalBimodule D e) (Der : WeakStarBoundedDeriv D e E), Der.IsInner)) ∧
    (∀ {G : Type} [DecidableEq G] (φ : G →₀ ℂ) (u : G → ℂ),
      (∀ x y : G, diagLeftAct u (discreteDiag φ) x y = diagRightAct (discreteDiag φ) u x y) ∧
      (∀ x : G, diagContract (discreteDiag φ) x = φ x)) ∧
    (∀ {G : Type} [Group G] [MeasurableSpace G] (μ : Measure G) (V : Set G),
      μ V ≠ 0 → μ V ≠ ⊤ → (∀ x : G, (fun t => x⁻¹ * t * x) ⁻¹' V = V) →
      ∀ x : G, (μ V).toReal⁻¹ * (μ (V ∩ (fun t => x⁻¹ * t * x) ⁻¹' V)).toReal = 1) ∧
    (∀ {C B A : Type} [NormedAddCommGroup C] [NormedSpace ℂ C]
      [NormedAddCommGroup B] [NormedSpace ℂ B]
      [NormedAddCommGroup A] [NormedSpace ℂ A]
      (ι : C →L[ℂ] B) (M₀ : StrongDual ℂ B) (Δ : StrongDual ℂ C →L[ℂ] A),
      ‖ι‖ ≤ 1 → ‖M₀‖ ≤ 1 → ‖Δ‖ ≤ 1 → ‖Δ (M₀.comp ι)‖ = 1 →
      ‖M₀.comp ι‖ = 1) :=
  sorry

theorem prop_4_sl3z :
    (∀ {ℓ₁ ℓ₂ : ℕ}, ℓ₁ ∣ ℓ₂ → sl3ZCongruence ℓ₂ ≤ sl3ZCongruence ℓ₁) ∧
    (∀ (L : Finset ℕ), (∀ m ∈ L, 0 < m) →
      ∃ ℓ₀ : ℕ, 0 < ℓ₀ ∧ ∀ ℓ : ℕ, ℓ₀ ∣ ℓ → ∀ m ∈ L, sl3ZCongruence ℓ ≤ sl3ZCongruence m) ∧
    (∀ (ℓ₀ ℓ : ℕ), ℓ₀ ∣ ℓ → ∀ (u : SL3Z → ℂ), FactorsThroughCongruence ℓ₀ u →
      (∀ g : SL3Z, sl3ZCongruenceDiag ℓ g g = 1) ∧
      (∀ g h : SL3Z, u g * sl3ZCongruenceDiag ℓ g h = sl3ZCongruenceDiag ℓ g h * u h)) ∧
    (∀ S : Sl3zObstructionSystem,
      (∀ ℓ a, ‖S.Xop ℓ a‖ ≤ ‖a‖ ∧ ‖S.Yop ℓ a‖ ≤ ‖a‖) ∧
      (∀ a, S.z a ∈ S.Kfd) ∧
      ((∀ a u, S.pair u (S.z a) = 0) ↔ (∀ a, S.z a = 0))) :=
  sorry

theorem discreteCswSystem_nonempty : Nonempty DiscreteCswSystem :=
  sorry

theorem sl3zObstructionSystem_nonempty : Nonempty Sl3zObstructionSystem :=
  sorry

theorem connectedIdealSplitting_nonempty : Nonempty (ConnectedIdealSplitting ℝ) :=
  sorry

theorem additiveQuotientData_nonempty : Nonempty AdditiveQuotientData :=
  sorry

theorem dualBanachAlg_nonempty : Nonempty DualBanachAlg :=
  sorry

end Rsw084
