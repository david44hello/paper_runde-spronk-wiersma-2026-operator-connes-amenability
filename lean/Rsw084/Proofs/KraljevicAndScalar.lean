/-
Copyright (c) 2026 Dave Goel.
Licensed under the Apache License, Version 2.0. See LICENSE and NOTICE.
-/
module

public import Mathlib.Algebra.Order.Floor.Ring
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Data.Finset.Card
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
public import Rsw084.Defs.RankOneSlowDual

/-!
# Proofs for Proposition 4.2 (Parts 1 & 3): Kraljević Edge Lattice, Scalar `c_{p,q}`, & Central Character
-/

@[expose] public section

namespace Rsw084

open scoped BigOperators

private lemma pochhammerR_pos {a : ℝ} (ha : 0 < a) (m : ℕ) : 0 < pochhammerR a m := by
  unfold pochhammerR
  refine Finset.prod_pos ?_
  intro j _
  have hj : (0 : ℝ) ≤ (j : ℝ) := Nat.cast_nonneg j
  linarith

/-- Kraljević step-2 edge-lattice spectral gap (Appendix A, Step 3(b)):
for every `n = k + 3 ≥ 3`, every non-scalar `M~`-parameter `p : Fin (k + 2) → ℝ`, and every `ν > 0`,
if `Λ ∩ (-ν, ν) = ∅`, then `ν ≤ n - 1`, i.e., `t = n - ν ≥ 1`. -/
theorem kraljevic_nonscalar_gap_proved {k : ℕ} (p : Fin (k + 2) → ℝ)
    (hp : IsNonScalarKraljevicParam p) :
    StrictAnti (kraljevicDeleted p) ∧
    (∀ j : Fin (k + 2), kraljevicDeleted p j ∈ kraljevicLattice p) ∧
    (∃ r : Fin (k + 1),
      4 ≤ kraljevicDeleted p r.castSucc - kraljevicDeleted p r.succ ∧
      kraljevicDeleted p r.castSucc - 2 ∈ kraljevicUndeleted p) ∧
    (∀ ν : ℝ, 0 < ν →
      (∀ x ∈ kraljevicUndeleted p, ¬ (-ν < x ∧ x < ν)) →
      ν ≤ ((k + 2 : ℕ) : ℝ) ∧ 1 ≤ ((k + 3 : ℕ) : ℝ) - ν) := by
  rcases hp with ⟨hanti, hint, r, hr⟩
  have hstrict : StrictAnti (kraljevicDeleted p) := by
    intro i j hij
    have hpij : p j ≤ p i := hanti (le_of_lt hij)
    have hnat : ((i : ℕ) : ℝ) < ((j : ℕ) : ℝ) := Nat.cast_lt.mpr hij
    unfold kraljevicDeleted
    linarith
  have hmemL : ∀ j : Fin (k + 2), kraljevicDeleted p j ∈ kraljevicLattice p := by
    intro j
    rcases hint j 0 with ⟨z, hz⟩
    refine ⟨z - (j : ℤ), ?_⟩
    unfold kraljevicDeleted
    simp only [Fin.val_zero, Nat.cast_zero, zero_add]
    push_cast
    linarith
  have hgap4 : 4 ≤ kraljevicDeleted p r.castSucc - kraljevicDeleted p r.succ := by
    unfold kraljevicDeleted
    simp only [Fin.val_castSucc, Fin.val_succ]
    push_cast
    linarith
  have hmid : kraljevicDeleted p r.castSucc - 2 ∈ kraljevicUndeleted p := by
    refine ⟨?_, ?_⟩
    · rcases hmemL r.castSucc with ⟨m, hm⟩
      refine ⟨m - 1, ?_⟩
      push_cast
      linarith
    · rintro ⟨j, hj⟩
      by_cases hle : j ≤ r.castSucc
      · have h1 : kraljevicDeleted p r.castSucc ≤ kraljevicDeleted p j :=
          hstrict.antitone hle
        linarith
      · have hlt : r.castSucc < j := lt_of_not_ge hle
        have hsucc : r.succ ≤ j := Nat.succ_le_of_lt hlt
        have h2 : kraljevicDeleted p j ≤ kraljevicDeleted p r.succ :=
          hstrict.antitone hsucc
        linarith
  refine ⟨hstrict, hmemL, ⟨r, hgap4, hmid⟩, ?_⟩
  intro ν hν hno
  have hle_bound : ν ≤ ((k + 2 : ℕ) : ℝ) := by
    by_contra hgt
    push Not at hgt
    set s0 : ℝ := kraljevicDeleted p 0
    set m0 : ℤ := Int.floor ((-ν - s0) / 2)
    set x0 : ℝ := s0 + 2 * (m0 : ℝ)
    have hx0_le : x0 ≤ -ν := by
      have hfl : (m0 : ℝ) ≤ (-ν - s0) / 2 := Int.floor_le _
      linarith
    have hx0_gt : -ν < x0 + 2 := by
      have hfl : (-ν - s0) / 2 < (m0 : ℝ) + 1 := Int.lt_floor_add_one _
      linarith
    let y : Fin (k + 2) → ℝ := fun t => x0 + 2 * (((t : ℕ) + 1 : ℕ) : ℝ)
    have hy_inj : Function.Injective y := by
      intro a b hab
      have h1 : (((a : ℕ) : ℝ)) = (((b : ℕ) : ℝ)) := by
        dsimp [y] at hab
        push_cast at hab
        linarith
      exact Fin.ext (Nat.cast_injective h1)
    have hy_in_del : ∀ t : Fin (k + 2), y t ∈ Set.range (kraljevicDeleted p) := by
      intro t
      have ht_memL : y t ∈ kraljevicLattice p := by
        refine ⟨m0 + ((t : ℕ) + 1 : ℤ), ?_⟩
        dsimp [y, x0, s0]
        push_cast
        ring
      have ht_gt : -ν < y t := by
        have ht0 : (0 : ℝ) ≤ (t : ℕ) := Nat.cast_nonneg _
        dsimp [y]
        push_cast
        linarith
      have ht_lt : y t < ν := by
        have ht_le : (t : ℕ) + 1 ≤ k + 2 := Nat.succ_le_of_lt t.isLt
        have ht_leR : (((t : ℕ) + 1 : ℕ) : ℝ) ≤ ((k + 2 : ℕ) : ℝ) := Nat.cast_le.mpr ht_le
        dsimp [y]
        linarith
      by_contra hnot
      exact hno (y t) ⟨ht_memL, hnot⟩ ⟨ht_gt, ht_lt⟩
    let imgY : Finset ℝ := Finset.univ.image y
    let imgS : Finset ℝ := Finset.univ.image (kraljevicDeleted p)
    have hsub : imgY ⊆ imgS := by
      intro z hz
      rcases Finset.mem_image.mp hz with ⟨t, -, rfl⟩
      rcases hy_in_del t with ⟨j, hj⟩
      exact Finset.mem_image.mpr ⟨j, Finset.mem_univ j, hj⟩
    have hcardY : imgY.card = k + 2 := by
      rw [Finset.card_image_of_injective _ hy_inj, Finset.card_univ, Fintype.card_fin]
    have hcardS : imgS.card ≤ k + 2 := by
      calc imgS.card ≤ (Finset.univ : Finset (Fin (k + 2))).card := Finset.card_image_le
      _ = k + 2 := by rw [Finset.card_univ, Fintype.card_fin]
    have heq : imgY = imgS := Finset.eq_of_subset_of_card_le hsub (by omega)
    have hrc_in : kraljevicDeleted p r.castSucc ∈ imgY := by
      rw [heq]
      exact Finset.mem_image.mpr ⟨r.castSucc, Finset.mem_univ _, rfl⟩
    have hrs_in : kraljevicDeleted p r.succ ∈ imgY := by
      rw [heq]
      exact Finset.mem_image.mpr ⟨r.succ, Finset.mem_univ _, rfl⟩
    rcases Finset.mem_image.mp hrc_in with ⟨tc, -, htc⟩
    rcases Finset.mem_image.mp hrs_in with ⟨ts, -, hts⟩
    have hrc_lt : kraljevicDeleted p r.castSucc < ν := by
      rw [← htc]
      have ht_le : (tc : ℕ) + 1 ≤ k + 2 := Nat.succ_le_of_lt tc.isLt
      have ht_leR : (((tc : ℕ) + 1 : ℕ) : ℝ) ≤ ((k + 2 : ℕ) : ℝ) := Nat.cast_le.mpr ht_le
      dsimp [y]
      linarith
    have hrs_gt : -ν < kraljevicDeleted p r.succ := by
      rw [← hts]
      have ht0 : (0 : ℝ) ≤ (ts : ℕ) := Nat.cast_nonneg _
      dsimp [y]
      push_cast
      linarith
    exact hno (kraljevicDeleted p r.castSucc - 2) hmid ⟨by linarith, by linarith⟩
  refine ⟨hle_bound, ?_⟩
  push_cast at hle_bound ⊢
  linarith

/-- Complete scalar Hermitian-form classification `c_{p,q}(α, ν)` for `SU~(n, 1)` (`n ≥ 2`,
Appendix A, Step 3(a)). -/
theorem scalar_hermitian_classification_proved (n : ℕ) (hn : 2 ≤ n) (t : ℝ)
    (_ht0 : 0 ≤ t) (ht : t < 1 / 4) :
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
        ∀ j : ℕ, j < j₀ → 2 * (n : ℝ) - t - |α| + 2 * (j : ℝ) < 0) := by
  have hnR : (2 : ℝ) ≤ (n : ℝ) := Nat.ofNat_le_cast.mpr hn
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro α hα p q
    have hα1 : -t < α := by linarith [(abs_lt.mp hα).1]
    have hα2 : α < t := (abs_lt.mp hα).2
    unfold scalarHermitianRatio
    refine mul_pos (div_pos ?_ ?_) (div_pos ?_ ?_)
    · exact pochhammerR_pos (by linarith) p
    · exact pochhammerR_pos (by linarith) p
    · exact pochhammerR_pos (by linarith) q
    · exact pochhammerR_pos (by linarith) q
  · intro α h1 h2
    have hc10 : scalarHermitianRatio n α t 1 0 =
        ((t + α) / 2) / ((2 * (n : ℝ) - t + α) / 2) := by
      unfold scalarHermitianRatio pochhammerR
      simp
    have hc01 : scalarHermitianRatio n α t 0 1 =
        ((t - α) / 2) / ((2 * (n : ℝ) - t - α) / 2) := by
      unfold scalarHermitianRatio pochhammerR
      simp
    by_cases hα0 : 0 ≤ α
    · right
      rw [abs_of_nonneg hα0] at h1 h2
      rw [hc01]
      exact div_neg_of_neg_of_pos (by linarith) (by linarith)
    · left
      have hαneg : α < 0 := lt_of_not_ge hα0
      rw [abs_of_neg hαneg] at h1 h2
      rw [hc10]
      exact div_neg_of_neg_of_pos (by linarith) (by linarith)
  · intro α m hm
    refine ⟨by linarith, ?_, ?_, by linarith⟩
    · intro j hj
      have hjR : (j : ℝ) ≤ (m : ℝ) := Nat.cast_le.mpr hj
      exact ⟨by linarith, by linarith⟩
    · have hden : (2 * (n : ℝ) - t - |α|) / 2 + ((m + 1 : ℕ) : ℝ) = 1 := by
        push_cast
        linarith
      rw [hden, div_one]
      push_cast
      linarith
  · intro α hge hne
    set x : ℝ := (|α| - (2 * (n : ℝ) - t)) / 2 with hx_def
    have hx0 : 0 ≤ x := by rw [hx_def]; linarith
    set m : ℕ := Nat.floor x
    have hm_le : (m : ℝ) ≤ x := Nat.floor_le hx0
    have hm_ne : (m : ℝ) ≠ x := by
      intro hEq
      apply hne m
      rw [hx_def] at hEq
      linarith
    have hm_lt : (m : ℝ) < x := lt_of_le_of_ne hm_le hm_ne
    have hx_lt : x < (m : ℝ) + 1 := Nat.lt_floor_add_one x
    refine ⟨m + 1, Nat.succ_le_succ (Nat.zero_le m), ?_, ?_, ?_, ?_⟩
    · rw [hx_def] at hx_lt; push_cast; linarith
    · rw [hx_def] at hm_lt; push_cast; linarith
    · rw [hx_def] at hm_lt; push_cast; linarith
    · intro j hj
      have hj_le : j ≤ m := Nat.le_of_lt_succ hj
      have hjR : (j : ℝ) ≤ (m : ℝ) := Nat.cast_le.mpr hj_le
      rw [hx_def] at hm_lt
      linarith

/-- Central-character injectivity on `(-1/4, 1/4)` and exclusion on `[δ, 1/2)` for `SU~(n, 1)`
(`n ≥ 1`, Section 4 & Appendix A Step 5). -/
theorem centralChar_injective_and_disjoint_proved (n : ℕ) (hn : 1 ≤ n) :
    (∀ α₁ α₂ : ℝ, |α₁| < 1 / 4 → |α₂| < 1 / 4 → centralChar n α₁ = centralChar n α₂ → α₁ = α₂) ∧
    (∀ δ α α' : ℝ, 0 < δ → δ < 1 / 4 → δ ≤ |α| → |α| < 1 / 2 → |α'| < δ →
      centralChar n α ≠ centralChar n α') := by
  have hn1 : (2 : ℝ) ≤ ((n + 1 : ℕ) : ℝ) := by
    have : 2 ≤ n + 1 := Nat.succ_le_succ hn
    exact Nat.ofNat_le_cast.mpr this
  have hpi : (0 : ℝ) < Real.pi := Real.pi_pos
  have hchar_eq : ∀ a b : ℝ, centralChar n a = centralChar n b →
      ∃ m : ℤ, a - b = (m : ℝ) * ((n + 1 : ℕ) : ℝ) := by
    intro a b hab
    unfold centralChar at hab
    rw [Complex.exp_eq_exp_iff_exists_int] at hab
    rcases hab with ⟨m, hm⟩
    refine ⟨m, ?_⟩
    have hC : ((a - b : ℝ) : ℂ) = (((m : ℝ) * ((n + 1 : ℕ) : ℝ) : ℝ) : ℂ) := by
      have h2piI : (2 * (Real.pi : ℂ) * Complex.I) ≠ 0 := by
        refine mul_ne_zero (mul_ne_zero two_ne_zero ?_) Complex.I_ne_zero
        exact Complex.ofReal_ne_zero.mpr (ne_of_gt hpi)
      have hnC : (((n + 1 : ℕ) : ℂ)) ≠ 0 := by
        exact Nat.cast_ne_zero.mpr (Nat.succ_ne_zero n)
      apply mul_left_cancel₀ h2piI
      have h1 : 2 * (Real.pi : ℂ) * Complex.I * (a : ℂ) =
          2 * (Real.pi : ℂ) * Complex.I * (b : ℂ) +
            (m : ℂ) * (2 * (Real.pi : ℂ) * Complex.I) * ((n + 1 : ℕ) : ℂ) := by
        have hmul := congrArg (fun z : ℂ => z * ((n + 1 : ℕ) : ℂ)) hm
        simp only [div_mul_cancel₀ _ hnC, add_mul] at hmul
        exact hmul
      simp only [Complex.ofReal_sub, Complex.ofReal_mul, Complex.ofReal_intCast, Complex.ofReal_natCast]
      linear_combination h1
    exact Complex.ofReal_injective hC
  refine ⟨?_, ?_⟩
  · intro α₁ α₂ h₁ h₂ heq
    rcases hchar_eq α₁ α₂ heq with ⟨m, hm⟩
    have hdiff : |α₁ - α₂| < 1 / 2 := by
      calc |α₁ - α₂| ≤ |α₁| + |α₂| := abs_sub α₁ α₂
      _ < 1 / 4 + 1 / 4 := add_lt_add h₁ h₂
      _ = 1 / 2 := by norm_num
    have hm0 : m = 0 := by
      by_contra hne
      have habsm : (1 : ℝ) ≤ |(m : ℝ)| := by
        have h1 : (1 : ℤ) ≤ |m| := Int.one_le_abs hne
        exact_mod_cast h1
      have hge : (2 : ℝ) ≤ |α₁ - α₂| := by
        have hpos : (0 : ℝ) ≤ ((n + 1 : ℕ) : ℝ) := by linarith
        rw [hm, abs_mul, abs_of_nonneg hpos]
        nlinarith
      linarith
    subst hm0
    simp only [Int.cast_zero, zero_mul] at hm
    linarith
  · intro δ α α' hδ0 hδ hαlo hαhi hα' heq
    rcases hchar_eq α α' heq with ⟨m, hm⟩
    have hdiff_hi : |α - α'| < 1 := by
      calc |α - α'| ≤ |α| + |α'| := abs_sub α α'
      _ < 1 / 2 + δ := add_lt_add hαhi hα'
      _ < 1 := by linarith
    have hm0 : m = 0 := by
      by_contra hne
      have habsm : (1 : ℝ) ≤ |(m : ℝ)| := by
        have h1 : (1 : ℤ) ≤ |m| := Int.one_le_abs hne
        exact_mod_cast h1
      have hge : (2 : ℝ) ≤ |α - α'| := by
        have hpos : (0 : ℝ) ≤ ((n + 1 : ℕ) : ℝ) := by linarith
        rw [hm, abs_mul, abs_of_nonneg hpos]
        nlinarith
      linarith
    subst hm0
    simp only [Int.cast_zero, zero_mul] at hm
    have : α = α' := by linarith
    subst this
    linarith

end Rsw084
