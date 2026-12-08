/-
Copyright (c) 2026 Dave Goel.
Licensed under the Apache License, Version 2.0. See LICENSE and NOTICE.
-/
module

public import Rsw084.Paper.Statements

/-!
# Standalone Registry Solution for Runde–Spronk–Wiersma (2026)

Proves all seven flagship standalone theorems declared in `RegistryChallenge.lean` directly from
the `Rsw084` library, using only Lean's three standard kernel foundations (`propext`,
`Classical.choice`, `Quot.sound`).
-/

@[expose] public section

namespace Rsw084Registry

open scoped BigOperators
open MeasureTheory

/-! ### Matching Definitions -/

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

def pochhammerR (a : ℝ) (m : ℕ) : ℝ :=
  ∏ j ∈ Finset.range m, (a + (j : ℝ))

noncomputable def hyp2F1Term (a b c z : ℝ) (m : ℕ) : ℝ :=
  (pochhammerR a m * pochhammerR b m) / (pochhammerR c m * (Nat.factorial m : ℝ)) * z ^ m

noncomputable def hyp2F1 (a b c z : ℝ) : ℝ :=
  ∑' m : ℕ, hyp2F1Term a b c z m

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

def lieBracketSpan (R L : Type) [CommRing R] [LieRing L] [LieAlgebra R L]
    (A B : Set L) : Submodule R L :=
  Submodule.span R {z : L | ∃ x ∈ A, ∃ y ∈ B, z = ⁅x, y⁆}

/-! ### Proofs of the Seven Unconditional Flagship Theorems -/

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
  ⟨Rsw084.thm_2_discrete.1,
   Rsw084.thm_2_discrete.2.1,
   Rsw084.thm_2_discrete.2.2.1⟩

theorem thm_discrete_orth_l1_and_c0 :
    (∀ {X : Type} [NormedAddCommGroup X] [NormedSpace ℂ X] (E : ℕ → X →L[ℂ] X),
      (∀ (N : ℕ) (x : Fin N → X), (∀ i, ‖x i‖ ≤ 1) → ‖∑ i : Fin N, E i (x i)‖ ≤ 1) →
      ∀ φ : StrongDual ℂ X, Summable (fun n => ‖φ.comp (E n)‖) ∧ (∑' n, ‖φ.comp (E n)‖) ≤ ‖φ‖) ∧
    (∀ {SigmaFd : Type} (dimFd : SigmaFd → ℕ) (ρ : SigmaFd → ℝ) (C : ℝ),
      (∀ σ, 0 < dimFd σ) → (∀ K : ℕ, Set.Finite {σ : SigmaFd | dimFd σ ≤ K}) →
      (∀ σ, 0 ≤ ρ σ) → (∀ σ, ρ σ ≤ C / (dimFd σ : ℝ)) →
      Filter.Tendsto ρ Filter.cofinite (nhds 0)) :=
  ⟨Rsw084.thm_2_discrete.2.2.2.1, Rsw084.thm_2_discrete.2.2.2.2.1⟩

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
  ⟨fun p h1 h2 h3 => Rsw084.prop_4_2_slow_dual.1 p ⟨h1, h2, h3⟩,
   Rsw084.prop_4_2_slow_dual.2.1⟩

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
  ⟨fun n hn δ t hδ ht0 ht => (Rsw084.prop_4_2_slow_dual.2.2.1 n hn δ t hδ ht0 ht).2,
   fun n hn δ α t hδ hα ht => (Rsw084.prop_4_2_slow_dual.2.2.2.1 n hn δ α t hδ hα ht).2,
   Rsw084.prop_4_2_slow_dual.2.2.2.2.1⟩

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
  Rsw084.prop_4_3_additivity k hk a δ t₁ t₂ Cw B D M γ hδ hδ1 ha haδ ht₁ ht₂ hγ hB hD hM
    φ c ψ R ν hφ_meas hφ_lb hφ_ub hφ_lim hc_pos hφ_err hR hψ_decomp hψ_asymp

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
  ⟨fun A I B p1 p2 hIA hBA hmulI hinter hnt hp1 hp2 hdec hp1I hp2I =>
    Rsw084.prop_3_3_case1
      { A := A
        I := I
        B := B
        I_sub_A := hIA
        B_sub_A := hBA
        mul_in_I := hmulI
        inter_eq_zero := hinter
        I_nontrivial := hnt
        p1 := p1
        p2 := p2
        p1_mem := hp1
        p2_mem := hp2
        decomp := hdec
        p1_on_I := hp1I
        p2_on_I := hp2I },
   fun r s₁ s hL hs₁ hs₁i =>
    let h := Rsw084.lem_b_1_n1 r s₁ s hL hs₁ hs₁i
    ⟨h.1, h.2.2⟩,
   fun d => (Rsw084.prop_4_4_spectral_gap.2.1 d).1,
   fun e => (Rsw084.prop_4_4_spectral_gap.2.2.1 e).1⟩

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
  ⟨Rsw084.thm_3_vdiag.1,
   Rsw084.prop_4_sl3z.1,
   Rsw084.prop_4_sl3z.2.1,
   Rsw084.prop_4_sl3z.2.2.1⟩

end Rsw084Registry
