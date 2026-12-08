/-
Copyright (c) 2026 Dave Goel.
Licensed under the Apache License, Version 2.0. See LICENSE and NOTICE.
-/
module

public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Algebra.Order.Floor.Ring
public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Analysis.PSeries
public import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Integral.DominatedConvergence
public import Mathlib.MeasureTheory.Measure.MeasureSpaceDef
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
public import Rsw084.Defs.RankOneSlowDual

/-!
# Proofs for Lemma 4.1 (`lem:Fk`), Proposition 4.2(2) (Hypergeometric Positivity), & Proposition 4.3 (Additivity)
-/

@[expose] public section

namespace Rsw084

open scoped BigOperators
open MeasureTheory

/-! ### Elementary Exponential & Hypergeometric Helpers -/

private lemma exp_sub_growth_bound (k : ℕ) (hk : 0 < k) (ε : ℝ) (hε : 0 < ε) :
    ∀ C₀ : ℝ, 0 < C₀ → ∀ M : ℝ, 0 ≤ M →
      ∃ R : ℝ, 0 ≤ R ∧ ∀ r : ℝ, R ≤ r →
        M * (1 + r) ^ ((k : ℝ)⁻¹) * Real.exp (-ε * r) < C₀ := by
  intro C₀ hC₀ M hM
  have hkR : (1 : ℝ) ≤ (k : ℝ) := Nat.one_le_cast.mpr hk
  have hkinv_le : ((k : ℝ)⁻¹) ≤ 1 := inv_le_one_of_one_le₀ hkR
  have hkinv_nn : (0 : ℝ) ≤ ((k : ℝ)⁻¹) := by positivity
  set R : ℝ := max 1 (8 * (M + 1) / (C₀ * ε ^ 2))
  refine ⟨R, le_trans (by norm_num) (le_max_left _ _), ?_⟩
  intro r hr
  have hr1 : 1 ≤ r := le_trans (le_max_left _ _) hr
  have hr2 : 8 * (M + 1) / (C₀ * ε ^ 2) ≤ r := le_trans (le_max_right _ _) hr
  have h1r : 1 ≤ 1 + r := by linarith
  have hpow : (1 + r) ^ ((k : ℝ)⁻¹) ≤ 1 + r := by
    calc (1 + r) ^ ((k : ℝ)⁻¹) ≤ (1 + r) ^ (1 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le h1r hkinv_le
      _ = 1 + r := Real.rpow_one _
  have hexp_lb : 1 + ε * r + ε ^ 2 * r ^ 2 / 4 ≤ Real.exp (ε * r) := by
    have hhalf : 1 + ε * r / 2 ≤ Real.exp (ε * r / 2) := by
      have := Real.add_one_le_exp (ε * r / 2)
      linarith
    have hsq : (1 + ε * r / 2) ^ 2 ≤ (Real.exp (ε * r / 2)) ^ 2 :=
      pow_le_pow_left₀ (by positivity) hhalf 2
    have hmul : (Real.exp (ε * r / 2)) ^ 2 = Real.exp (ε * r) := by
      rw [sq, ← Real.exp_add]
      congr 1; ring
    rw [hmul] at hsq
    nlinarith
  have hexp_pos : 0 < Real.exp (ε * r) := Real.exp_pos _
  have hnum : M * (1 + r) ^ ((k : ℝ)⁻¹) ≤ (M + 1) * (2 * r) := by
    nlinarith [Real.rpow_nonneg (by linarith : 0 ≤ 1 + r) ((k : ℝ)⁻¹)]
  have hden : (M + 1) * (2 * r) < C₀ * Real.exp (ε * r) := by
    have h1 : 8 * (M + 1) ≤ r * (C₀ * ε ^ 2) := by
      have hpos : 0 < C₀ * ε ^ 2 := by positivity
      exact (div_le_iff₀ hpos).mp hr2
    have h2 : 8 * (M + 1) * r ≤ C₀ * ε ^ 2 * r ^ 2 := by nlinarith
    have h3 : C₀ * (1 + ε * r + ε ^ 2 * r ^ 2 / 4) ≤ C₀ * Real.exp (ε * r) :=
      mul_le_mul_of_nonneg_left hexp_lb (le_of_lt hC₀)
    nlinarith
  have hfinal : M * (1 + r) ^ ((k : ℝ)⁻¹) < C₀ * Real.exp (ε * r) := lt_of_le_of_lt hnum hden
  rw [show -ε * r = -(ε * r) by ring, Real.exp_neg]
  calc M * (1 + r) ^ ((k : ℝ)⁻¹) * (Real.exp (ε * r))⁻¹
      < (C₀ * Real.exp (ε * r)) * (Real.exp (ε * r))⁻¹ :=
        mul_lt_mul_of_pos_right hfinal (inv_pos.mpr hexp_pos)
    _ = C₀ := mul_inv_cancel_right₀ (ne_of_gt hexp_pos) C₀

private lemma tendsto_poly_exp_zero (k : ℕ) (hk : 0 < k) (ε : ℝ) (hε : 0 < ε) (M : ℝ) (hM : 0 ≤ M) :
    Filter.Tendsto (fun r => M * (1 + r) ^ ((k : ℝ)⁻¹) * Real.exp (-ε * r)) Filter.atTop (nhds 0) := by
  rw [Metric.tendsto_atTop]
  intro η hη
  rcases exp_sub_growth_bound k hk ε hε η hη M hM with ⟨R, hR0, hR⟩
  refine ⟨R, ?_⟩
  intro r hr
  rw [Real.dist_eq, sub_zero, abs_of_nonneg]
  · exact hR r hr
  · have : 0 ≤ 1 + r := by linarith
    positivity

/-- Lemma 4.1 (`lem:Fk`): Schmidt/Cauchy–Schwarz decay bound, `k`-th root extraction, and
membership threshold separation (`t > δ_k` vs `t < δ_k`). -/
theorem lem_4_1_Fk_proved :
    (∀ {ι : Type} (s : Finset ι) (d m r : ι → ℕ) (p : ι → ℝ) (Ξ : ℝ),
      0 ≤ Ξ → (∀ i ∈ s, r i ≤ m i) → (∀ i ∈ s, 0 ≤ p i) →
      Ξ * (∑ i ∈ s, Real.sqrt ((d i : ℝ) * (r i : ℝ)) * p i) ^ 2 ≤
        (∑ i ∈ s, (m i : ℝ) * (d i : ℝ)) * Ξ * (∑ i ∈ s, p i ^ 2)) ∧
    (∀ (k : ℕ) (ρ C₀ d u r : ℝ), 0 < k → 0 ≤ C₀ → 0 ≤ d → 0 ≤ u → 0 ≤ r →
      u ^ k ≤ d ^ k * C₀ * (1 + r) * Real.exp (-ρ * r) →
      u ≤ d * C₀ ^ ((k : ℝ)⁻¹) * (1 + r) ^ ((k : ℝ)⁻¹) * Real.exp (-(ρ / (k : ℝ)) * r)) ∧
    (∀ (k : ℕ) (ρ t c M : ℝ), 0 < k → 0 < ρ → t < ρ / (k : ℝ) → 0 < c → 0 ≤ M →
      ∃ r : ℝ, 0 ≤ r ∧ M * (1 + r) ^ ((k : ℝ)⁻¹) * Real.exp (-(ρ / (k : ℝ)) * r) < c * Real.exp (-t * r)) := by
  refine ⟨?_, ?_, ?_⟩
  · intro ι s d m r p Ξ hΞ hrm _hp
    have hcs : (∑ i ∈ s, Real.sqrt ((d i : ℝ) * (r i : ℝ)) * p i) ^ 2 ≤
        (∑ i ∈ s, (Real.sqrt ((d i : ℝ) * (r i : ℝ))) ^ 2) * (∑ i ∈ s, p i ^ 2) :=
      Finset.sum_mul_sq_le_sq_mul_sq s (fun i => Real.sqrt ((d i : ℝ) * (r i : ℝ))) p
    have hsum_le : ∑ i ∈ s, (Real.sqrt ((d i : ℝ) * (r i : ℝ))) ^ 2 ≤
        ∑ i ∈ s, (m i : ℝ) * (d i : ℝ) := by
      refine Finset.sum_le_sum ?_
      intro i hi
      rw [Real.sq_sqrt (by positivity)]
      have hri : (r i : ℝ) ≤ (m i : ℝ) := Nat.cast_le.mpr (hrm i hi)
      have hdi : (0 : ℝ) ≤ (d i : ℝ) := Nat.cast_nonneg _
      nlinarith
    have hp2_nn : 0 ≤ ∑ i ∈ s, p i ^ 2 := Finset.sum_nonneg (fun _ _ => sq_nonneg _)
    have h1 : (∑ i ∈ s, Real.sqrt ((d i : ℝ) * (r i : ℝ)) * p i) ^ 2 ≤
        (∑ i ∈ s, (m i : ℝ) * (d i : ℝ)) * (∑ i ∈ s, p i ^ 2) :=
      le_trans hcs (mul_le_mul_of_nonneg_right hsum_le hp2_nn)
    nlinarith
  · intro k ρ C₀ d u r hk hC₀ hd hu hr hpow
    have hkR : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk
    have hk_ne : (k : ℝ) ≠ 0 := ne_of_gt hkR
    have hkinv : (0 : ℝ) ≤ ((k : ℝ)⁻¹) := by positivity
    have hrpow := Real.rpow_le_rpow (pow_nonneg hu k) hpow hkinv
    have hlhs : (u ^ k) ^ ((k : ℝ)⁻¹) = u := by
      rw [← Real.rpow_natCast u k, ← Real.rpow_mul hu, mul_inv_cancel₀ hk_ne, Real.rpow_one]
    have hd_rpow : (d ^ k) ^ ((k : ℝ)⁻¹) = d := by
      rw [← Real.rpow_natCast d k, ← Real.rpow_mul hd, mul_inv_cancel₀ hk_ne, Real.rpow_one]
    have hexp_rpow : (Real.exp (-ρ * r)) ^ ((k : ℝ)⁻¹) = Real.exp (-(ρ / (k : ℝ)) * r) := by
      rw [← Real.exp_mul]
      congr 1; ring
    have hrhs : (d ^ k * C₀ * (1 + r) * Real.exp (-ρ * r)) ^ ((k : ℝ)⁻¹) =
        d * C₀ ^ ((k : ℝ)⁻¹) * (1 + r) ^ ((k : ℝ)⁻¹) * Real.exp (-(ρ / (k : ℝ)) * r) := by
      rw [Real.mul_rpow (by positivity) (le_of_lt (Real.exp_pos _)),
        Real.mul_rpow (by positivity) (by linarith),
        Real.mul_rpow (pow_nonneg hd k) hC₀,
        hd_rpow, hexp_rpow]
    rw [hlhs, hrhs] at hrpow
    exact hrpow
  · intro k ρ t c M hk _hρ ht hc hM
    rcases exp_sub_growth_bound k hk (ρ / (k : ℝ) - t) (by linarith) c hc M hM with ⟨R, hR0, hR⟩
    refine ⟨R, hR0, ?_⟩
    have h1 := hR R (le_refl R)
    have hmul := mul_lt_mul_of_pos_right h1 (Real.exp_pos (-t * R))
    have hexp : Real.exp (-(ρ / (k : ℝ) - t) * R) * Real.exp (-t * R) =
        Real.exp (-(ρ / (k : ℝ)) * R) := by
      rw [← Real.exp_add]; congr 1; ring
    calc M * (1 + R) ^ ((k : ℝ)⁻¹) * Real.exp (-(ρ / (k : ℝ)) * R)
        = M * (1 + R) ^ ((k : ℝ)⁻¹) * Real.exp (-(ρ / (k : ℝ) - t) * R) * Real.exp (-t * R) := by
          rw [← hexp]; ring
      _ < c * Real.exp (-t * R) := hmul

/-! ### Unified `{}_2F_1` Power-Series Engine (MVT Telescoping) -/

private lemma pochhammerR_nonneg {a : ℝ} (ha : 0 ≤ a) (m : ℕ) : 0 ≤ pochhammerR a m := by
  unfold pochhammerR
  exact Finset.prod_nonneg (fun j _ => by linarith [Nat.cast_nonneg (α := ℝ) j])

private lemma pochhammerR_pos' {a : ℝ} (ha : 0 < a) (m : ℕ) : 0 < pochhammerR a m := by
  unfold pochhammerR
  exact Finset.prod_pos (fun j _ => by linarith [Nat.cast_nonneg (α := ℝ) j])

private lemma pochhammerR_succ (a : ℝ) (m : ℕ) :
    pochhammerR a (m + 1) = pochhammerR a m * (a + (m : ℝ)) := by
  unfold pochhammerR
  rw [Finset.prod_range_succ]

private lemma pochhammerR_zero (a : ℝ) : pochhammerR a 0 = 1 := by
  simp [pochhammerR]

private lemma hyp2F1Term_zero (a b c z : ℝ) : hyp2F1Term a b c z 0 = 1 := by
  simp [hyp2F1Term, pochhammerR_zero]

private lemma hyp2F1Term_eq_mul_pow (a b c z : ℝ) (m : ℕ) :
    hyp2F1Term a b c z m = hyp2F1Term a b c 1 m * z ^ m := by
  simp [hyp2F1Term]

private lemma hyp2F1Term_succ_one (a b c : ℝ) (m : ℕ) :
    hyp2F1Term a b c 1 (m + 1) =
      hyp2F1Term a b c 1 m * (((a + (m : ℝ)) * (b + (m : ℝ))) / ((c + (m : ℝ)) * ((m + 1 : ℕ) : ℝ))) := by
  unfold hyp2F1Term
  simp only [one_pow, mul_one, pochhammerR_succ, Nat.factorial_succ, Nat.cast_mul]
  rw [div_mul_div_comm]
  congr 1 <;> ring

private lemma one_sub_mul_le_rpow_of_one_le {x p : ℝ} (hx0 : 0 ≤ x) (hx1 : x < 1) (hp : 1 ≤ p) :
    1 - p * x ≤ (1 - x) ^ p := by
  rcases eq_or_lt_of_le hx0 with rfl | hxpos
  · simp
  · have hlt : 1 - x < 1 := by linarith
    have hcont : ContinuousOn (fun u : ℝ => u ^ p) (Set.Icc (1 - x) 1) := by
      intro u hu
      exact (Real.continuousAt_rpow_const u p (Or.inl (by linarith [hu.1]))).continuousWithinAt
    have hdiff : ∀ u ∈ Set.Ioo (1 - x) 1,
        HasDerivAt (fun t : ℝ => t ^ p) (p * u ^ (p - 1)) u := by
      intro u hu
      exact Real.hasDerivAt_rpow_const (Or.inl (by linarith [hu.1]))
    obtain ⟨ξ, hξ, hslope⟩ := exists_hasDerivAt_eq_slope (fun u : ℝ => u ^ p)
      (fun u => p * u ^ (p - 1)) hlt hcont hdiff
    have hξ_pos : 0 < ξ := by linarith [hξ.1]
    have hξ_le : ξ ≤ 1 := le_of_lt hξ.2
    have hpow_le : ξ ^ (p - 1) ≤ 1 := Real.rpow_le_one (le_of_lt hξ_pos) hξ_le (by linarith)
    have hval : (1 : ℝ) ^ p - (1 - x) ^ p = p * ξ ^ (p - 1) * x := by
      have hxne : (1 : ℝ) - (1 - x) ≠ 0 := by linarith
      have h1 := (eq_div_iff hxne).mp hslope
      linarith
    rw [Real.one_rpow] at hval
    have hmul : p * ξ ^ (p - 1) * x ≤ p * 1 * x :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hpow_le (by linarith)) hx0
    linarith

private lemma mvt_rpow_one_sub_sigma {σ : ℝ} (hσ0 : 0 < σ) (hσ1 : σ < 1) (m : ℕ) :
    (1 - σ) * ((m + 1 : ℕ) : ℝ) ^ (-σ) ≤
      ((m + 1 : ℕ) : ℝ) ^ (1 - σ) - (m : ℝ) ^ (1 - σ) := by
  have hlt : (m : ℝ) < ((m + 1 : ℕ) : ℝ) := by push_cast; linarith
  have hcont : ContinuousOn (fun u : ℝ => u ^ (1 - σ)) (Set.Icc (m : ℝ) ((m + 1 : ℕ) : ℝ)) := by
    intro u _
    exact (Real.continuousAt_rpow_const u (1 - σ) (Or.inr (by linarith))).continuousWithinAt
  have hdiff : ∀ u ∈ Set.Ioo (m : ℝ) ((m + 1 : ℕ) : ℝ),
      HasDerivAt (fun t : ℝ => t ^ (1 - σ)) ((1 - σ) * u ^ ((1 - σ) - 1)) u := by
    intro u hu
    have hm0 : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m
    exact Real.hasDerivAt_rpow_const (Or.inl (by linarith [hu.1]))
  obtain ⟨ξ, hξ, hslope⟩ := exists_hasDerivAt_eq_slope (fun u : ℝ => u ^ (1 - σ))
    (fun u => (1 - σ) * u ^ ((1 - σ) - 1)) hlt hcont hdiff
  have hden : ((m + 1 : ℕ) : ℝ) - (m : ℝ) = 1 := by push_cast; ring
  rw [hden, div_one] at hslope
  rw [show (1 - σ) - 1 = -σ by ring] at hslope
  have hξ_pos : 0 < ξ := lt_of_le_of_lt (Nat.cast_nonneg m) hξ.1
  have hpow : ((m + 1 : ℕ) : ℝ) ^ (-σ) ≤ ξ ^ (-σ) := by
    rw [Real.rpow_neg (by positivity), Real.rpow_neg (le_of_lt hξ_pos)]
    exact inv_anti₀ (Real.rpow_pos_of_pos hξ_pos σ)
      (Real.rpow_le_rpow (le_of_lt hξ_pos) (le_of_lt hξ.2) (le_of_lt hσ0))
  nlinarith

private lemma mvt_rpow_neg_sigma {σ : ℝ} (hσ0 : 0 < σ) (m : ℕ) (hm : 1 ≤ m) :
    σ * ((m + 1 : ℕ) : ℝ) ^ (-(1 + σ)) ≤
      (m : ℝ) ^ (-σ) - ((m + 1 : ℕ) : ℝ) ^ (-σ) := by
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (Nat.lt_of_lt_of_le Nat.zero_lt_one hm)
  have hlt : (m : ℝ) < ((m + 1 : ℕ) : ℝ) := by push_cast; linarith
  have hcont : ContinuousOn (fun u : ℝ => u ^ (-σ)) (Set.Icc (m : ℝ) ((m + 1 : ℕ) : ℝ)) := by
    intro u hu
    exact (Real.continuousAt_rpow_const u (-σ) (Or.inl (by linarith [hu.1]))).continuousWithinAt
  have hdiff : ∀ u ∈ Set.Ioo (m : ℝ) ((m + 1 : ℕ) : ℝ),
      HasDerivAt (fun t : ℝ => t ^ (-σ)) ((-σ) * u ^ (-σ - 1)) u := by
    intro u hu
    exact Real.hasDerivAt_rpow_const (Or.inl (by linarith [hu.1]))
  obtain ⟨ξ, hξ, hslope⟩ := exists_hasDerivAt_eq_slope (fun u : ℝ => u ^ (-σ))
    (fun u => (-σ) * u ^ (-σ - 1)) hlt hcont hdiff
  have hden : ((m + 1 : ℕ) : ℝ) - (m : ℝ) = 1 := by push_cast; ring
  rw [hden, div_one] at hslope
  rw [show -σ - 1 = -(1 + σ) by ring] at hslope
  have hξ_pos : 0 < ξ := lt_trans hm_pos hξ.1
  have hpow : ((m + 1 : ℕ) : ℝ) ^ (-(1 + σ)) ≤ ξ ^ (-(1 + σ)) := by
    rw [Real.rpow_neg (by positivity), Real.rpow_neg (le_of_lt hξ_pos)]
    exact inv_anti₀ (Real.rpow_pos_of_pos hξ_pos (1 + σ))
      (Real.rpow_le_rpow (le_of_lt hξ_pos) (le_of_lt hξ.2) (by linarith))
  nlinarith

private lemma one_sub_pow_le_mul (ε : ℝ) (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1) (m : ℕ) :
    1 - (1 - ε) ^ m ≤ (m : ℝ) * ε := by
  induction m with
  | zero => simp
  | succ n ih =>
    have hpow_le : (1 - ε) ^ n ≤ 1 := pow_le_one₀ (by linarith) (by linarith)
    rw [pow_succ]
    push_cast
    nlinarith

private lemma hyp2F1_term_decay_bound (a b c : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 < c)
    (hcab : 0 < c - a * b) (hs : 0 < c - a - b) :
    ∃ C₀ : ℝ, 0 < C₀ ∧ ∀ m : ℕ,
      hyp2F1Term a b c 1 m ≤ C₀ * ((m + 1 : ℕ) : ℝ) ^ (-(1 + (c - a - b))) := by
  set σ : ℝ := c - a - b
  set M : ℝ := max 2 (max (c + 1) ((1 + σ) * c / (c - a * b)))
  have hM2 : 2 ≤ M := le_max_left _ _
  have hMc1 : c + 1 ≤ M := le_trans (le_max_left _ _) (le_max_right _ _)
  have hMrat : (1 + σ) * c / (c - a * b) ≤ M := le_trans (le_max_right _ _) (le_max_right _ _)
  have hM1_pos : 0 < M - 1 := by linarith
  have hstep : ∀ m : ℕ,
      hyp2F1Term a b c 1 (m + 1) ≤
        hyp2F1Term a b c 1 m * (((m : ℝ) + M - 1) / ((m : ℝ) + M)) ^ (1 + σ) := by
    intro m
    have hm0 : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m
    have hcm_pos : 0 < (c + (m : ℝ)) * ((m + 1 : ℕ) : ℝ) := by positivity
    have hMm_pos : 0 < (m : ℝ) + M := by linarith
    have hu_nn : 0 ≤ hyp2F1Term a b c 1 m := by
      unfold hyp2F1Term
      have hnum : 0 ≤ pochhammerR a m * pochhammerR b m :=
        mul_nonneg (pochhammerR_nonneg ha m) (pochhammerR_nonneg hb m)
      have hden : 0 < pochhammerR c m * (Nat.factorial m : ℝ) :=
        mul_pos (pochhammerR_pos' hc m) (Nat.cast_pos.mpr (Nat.factorial_pos m))
      rw [one_pow, mul_one]
      exact div_nonneg hnum (le_of_lt hden)
    have hratio : ((a + (m : ℝ)) * (b + (m : ℝ))) / ((c + (m : ℝ)) * ((m + 1 : ℕ) : ℝ)) ≤
        1 - (1 + σ) / ((m : ℝ) + M) := by
      have hdiff : 1 - ((a + (m : ℝ)) * (b + (m : ℝ))) / ((c + (m : ℝ)) * ((m + 1 : ℕ) : ℝ)) =
          ((1 + σ) * (m : ℝ) + (c - a * b)) / ((c + (m : ℝ)) * ((m + 1 : ℕ) : ℝ)) := by
        field_simp
        push_cast
        dsimp [σ]
        ring
      have hgoal : (1 + σ) / ((m : ℝ) + M) ≤
          ((1 + σ) * (m : ℝ) + (c - a * b)) / ((c + (m : ℝ)) * ((m + 1 : ℕ) : ℝ)) := by
        rw [div_le_div_iff₀ hMm_pos hcm_pos]
        have hconst : (1 + σ) * c ≤ M * (c - a * b) := by
          have := (div_le_iff₀ hcab).mp hMrat
          linarith
        have hlin : (1 + σ) * (c + 1) ≤ (1 + σ) * M + (c - a * b) := by nlinarith
        push_cast
        nlinarith
      linarith
    have hbern : 1 - (1 + σ) / ((m : ℝ) + M) ≤ (((m : ℝ) + M - 1) / ((m : ℝ) + M)) ^ (1 + σ) := by
      have h1 : (((m : ℝ) + M - 1) / ((m : ℝ) + M)) = 1 - 1 / ((m : ℝ) + M) := by
        field_simp
      rw [h1]
      have hx0 : 0 ≤ 1 / ((m : ℝ) + M) := by positivity
      have hx1 : 1 / ((m : ℝ) + M) < 1 := by
        rw [div_lt_one hMm_pos]; linarith
      have hb := one_sub_mul_le_rpow_of_one_le hx0 hx1 (by linarith : 1 ≤ 1 + σ)
      rwa [mul_one_div] at hb
    rw [hyp2F1Term_succ_one]
    exact mul_le_mul_of_nonneg_left (le_trans hratio hbern) hu_nn
  have htel : ∀ m : ℕ, hyp2F1Term a b c 1 m ≤ ((M - 1) / ((m : ℝ) + M - 1)) ^ (1 + σ) := by
    intro m
    induction m with
    | zero =>
      rw [hyp2F1Term_zero]
      simp only [Nat.cast_zero, zero_add, div_self (ne_of_gt hM1_pos), Real.one_rpow, le_refl]
    | succ n ih =>
      have hn0 : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
      have h1 : 0 ≤ (M - 1) / ((n : ℝ) + M - 1) := div_nonneg (le_of_lt hM1_pos) (by linarith)
      have h2 : 0 ≤ ((n : ℝ) + M - 1) / ((n : ℝ) + M) := div_nonneg (by linarith) (by linarith)
      calc hyp2F1Term a b c 1 (n + 1)
          ≤ hyp2F1Term a b c 1 n * (((n : ℝ) + M - 1) / ((n : ℝ) + M)) ^ (1 + σ) := hstep n
        _ ≤ ((M - 1) / ((n : ℝ) + M - 1)) ^ (1 + σ) *
              (((n : ℝ) + M - 1) / ((n : ℝ) + M)) ^ (1 + σ) :=
            mul_le_mul_of_nonneg_right ih (Real.rpow_nonneg h2 _)
        _ = (((M - 1) / ((n : ℝ) + M - 1)) * (((n : ℝ) + M - 1) / ((n : ℝ) + M))) ^ (1 + σ) := by
            rw [← Real.mul_rpow h1 h2]
        _ = ((M - 1) / (((n + 1 : ℕ) : ℝ) + M - 1)) ^ (1 + σ) := by
            congr 1
            have hne : (n : ℝ) + M - 1 ≠ 0 := by linarith
            rw [div_mul_div_cancel₀ hne]
            push_cast
            ring_nf
  refine ⟨(M - 1) ^ (1 + σ), Real.rpow_pos_of_pos hM1_pos _, ?_⟩
  intro m
  have hm0 : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m
  have hden_le : ((m + 1 : ℕ) : ℝ) ≤ (m : ℝ) + M - 1 := by push_cast; linarith
  have hden_pos : 0 < (m : ℝ) + M - 1 := by linarith
  calc hyp2F1Term a b c 1 m
      ≤ ((M - 1) / ((m : ℝ) + M - 1)) ^ (1 + σ) := htel m
    _ = (M - 1) ^ (1 + σ) / ((m : ℝ) + M - 1) ^ (1 + σ) :=
        Real.div_rpow (le_of_lt hM1_pos) (le_of_lt hden_pos) _
    _ = (M - 1) ^ (1 + σ) * ((m : ℝ) + M - 1) ^ (-(1 + σ)) := by
        rw [div_eq_mul_inv, Real.rpow_neg (le_of_lt hden_pos)]
    _ ≤ (M - 1) ^ (1 + σ) * ((m + 1 : ℕ) : ℝ) ^ (-(1 + σ)) := by
        refine mul_le_mul_of_nonneg_left ?_ (Real.rpow_nonneg (le_of_lt hM1_pos) _)
        rw [Real.rpow_neg (le_of_lt hden_pos), Real.rpow_neg (by positivity)]
        exact inv_anti₀ (Real.rpow_pos_of_pos (by positivity) _)
          (Real.rpow_le_rpow (by positivity) hden_le (by linarith))

private lemma hyp2F1_tail_decay (a b c ρ δ t C₀ : ℝ)
    (hC₀_pos : 0 < C₀) (hρ_case : ρ = 1 ∨ 3 / 2 ≤ ρ)
    (hδ : δ < 1 / 4) (ht_pos : 0 < t) (ht : t ≤ δ) (hσ_eq : c - a - b = ρ - t) (hσ_pos : 0 < c - a - b)
    (hdecay : ∀ m : ℕ, hyp2F1Term a b c 1 m ≤ C₀ * ((m + 1 : ℕ) : ℝ) ^ (-(1 + (c - a - b))))
    (hu_nn : ∀ m : ℕ, 0 ≤ hyp2F1Term a b c 1 m)
    (hu_summable : Summable (fun m => hyp2F1Term a b c 1 m))
    (hz_summable : ∀ r : ℝ, Summable (fun m => hyp2F1Term a b c ((Real.tanh r) ^ 2) m)) :
    ∃ C₂ : ℝ, 0 ≤ C₂ ∧ ∀ r : ℝ, 0 ≤ r →
      hyp2F1 a b c 1 - hyp2F1 a b c ((Real.tanh r) ^ 2) ≤
        C₂ * Real.exp (-(min 2 (2 * ρ - 2 * δ)) * r) := by
  set σ : ℝ := c - a - b
  set γ : ℝ := min 2 (2 * ρ - 2 * δ)
  have hγ_le2 : γ ≤ 2 := min_le_left _ _
  have hγ_le2σ : γ ≤ 2 * σ := by
    calc γ ≤ 2 * ρ - 2 * δ := min_le_right _ _
      _ ≤ 2 * (ρ - t) := by linarith
      _ = 2 * σ := by dsimp [σ]; linarith
  have hcosh_ge : ∀ r : ℝ, Real.exp r / 2 ≤ Real.cosh r := by
    intro r; rw [Real.cosh_eq]; linarith [Real.exp_pos (-r)]
  have hsech : ∀ r : ℝ, 1 - (Real.tanh r) ^ 2 = ((Real.cosh r) ^ 2)⁻¹ := by
    intro r
    have hch : Real.cosh r ≠ 0 := ne_of_gt (Real.cosh_pos r)
    rw [Real.tanh_eq_sinh_div_cosh, div_pow]
    have hcs := Real.cosh_sq_sub_sinh_sq r
    field_simp
    linarith
  have hsech_ub : ∀ r : ℝ, ((Real.cosh r) ^ 2)⁻¹ ≤ 4 * Real.exp (-2 * r) := by
    intro r
    have hch : Real.exp r / 2 ≤ Real.cosh r := hcosh_ge r
    have hch2 : Real.exp (2 * r) / 4 ≤ (Real.cosh r) ^ 2 := by
      have hsq : (Real.exp r / 2) ^ 2 ≤ (Real.cosh r) ^ 2 :=
        pow_le_pow_left₀ (by positivity) hch 2
      have h2 : (Real.exp r / 2) ^ 2 = Real.exp (2 * r) / 4 := by
        rw [div_pow, sq, ← Real.exp_add, show r + r = 2 * r by ring]; norm_num
      linarith
    have hpos : 0 < Real.exp (2 * r) / 4 := by positivity
    calc ((Real.cosh r) ^ 2)⁻¹ ≤ (Real.exp (2 * r) / 4)⁻¹ := inv_anti₀ hpos hch2
      _ = 4 * Real.exp (-2 * r) := by
        rw [inv_div, div_eq_mul_inv, ← Real.exp_neg, show -(2 * r) = -2 * r by ring]
  by_cases hσ1 : 1 < σ
  · have hS1_summ : Summable (fun m : ℕ => ((m + 1 : ℕ) : ℝ) ^ (-σ)) := by
      have h1 : Summable (fun m : ℕ => ((m : ℝ) ^ σ)⁻¹) := Real.summable_nat_rpow_inv.mpr hσ1
      have h2 : Summable (fun m : ℕ => (((m + 1 : ℕ) : ℝ) ^ σ)⁻¹) :=
        h1.comp_injective Nat.succ_injective
      have h3 : (fun m : ℕ => ((m + 1 : ℕ) : ℝ) ^ (-σ)) =
          (fun m : ℕ => (((m + 1 : ℕ) : ℝ) ^ σ)⁻¹) := by
        ext m; rw [Real.rpow_neg (by positivity)]
      rw [h3]; exact h2
    set S₁ : ℝ := ∑' m : ℕ, ((m + 1 : ℕ) : ℝ) ^ (-σ)
    have hS₁_nn : 0 ≤ S₁ := tsum_nonneg (fun _ => Real.rpow_nonneg (by positivity) _)
    refine ⟨4 * C₀ * S₁, by positivity, ?_⟩
    intro r hr
    set ε : ℝ := ((Real.cosh r) ^ 2)⁻¹
    have hε0 : 0 ≤ ε := by positivity
    have hε1 : ε ≤ 1 := by
      dsimp [ε]
      exact inv_le_one_of_one_le₀ (by nlinarith [Real.cosh_sq_sub_sinh_sq r, sq_nonneg (Real.sinh r)])
    have hdiff_eq : (fun m : ℕ => hyp2F1Term a b c 1 m * (1 - (1 - ε) ^ m)) =
        (fun m : ℕ => hyp2F1Term a b c 1 m - hyp2F1Term a b c ((Real.tanh r) ^ 2) m) := by
      ext m
      rw [show (Real.tanh r) ^ 2 = 1 - ε by linarith [hsech r], hyp2F1Term_eq_mul_pow a b c (1 - ε) m]
      ring
    have hsub : hyp2F1 a b c 1 - hyp2F1 a b c ((Real.tanh r) ^ 2) =
        ∑' m : ℕ, hyp2F1Term a b c 1 m * (1 - (1 - ε) ^ m) := by
      unfold hyp2F1
      rw [← Summable.tsum_sub hu_summable (hz_summable r), ← hdiff_eq]
    rw [hsub]
    have hterm_le : ∀ m : ℕ, hyp2F1Term a b c 1 m * (1 - (1 - ε) ^ m) ≤
        (C₀ * ε) * ((m + 1 : ℕ) : ℝ) ^ (-σ) := by
      intro m
      have h1 : 1 - (1 - ε) ^ m ≤ ((m + 1 : ℕ) : ℝ) * ε := by
        have := one_sub_pow_le_mul ε hε0 hε1 m
        push_cast; nlinarith
      have h2 : hyp2F1Term a b c 1 m * (1 - (1 - ε) ^ m) ≤
          (C₀ * ((m + 1 : ℕ) : ℝ) ^ (-(1 + σ))) * (((m + 1 : ℕ) : ℝ) * ε) :=
        mul_le_mul (hdecay m) h1 (by
          have : (1 - ε) ^ m ≤ 1 := pow_le_one₀ (by linarith) (by linarith)
          linarith) (by positivity)
      have hpow : ((m + 1 : ℕ) : ℝ) ^ (-(1 + σ)) * ((m + 1 : ℕ) : ℝ) =
          ((m + 1 : ℕ) : ℝ) ^ (-σ) := by
        conv_rhs => rw [show -σ = -(1 + σ) + 1 by ring]
        rw [Real.rpow_add (by positivity), Real.rpow_one]
      calc hyp2F1Term a b c 1 m * (1 - (1 - ε) ^ m)
          ≤ (C₀ * ((m + 1 : ℕ) : ℝ) ^ (-(1 + σ))) * (((m + 1 : ℕ) : ℝ) * ε) := h2
        _ = (C₀ * ε) * (((m + 1 : ℕ) : ℝ) ^ (-(1 + σ)) * ((m + 1 : ℕ) : ℝ)) := by ring
        _ = (C₀ * ε) * ((m + 1 : ℕ) : ℝ) ^ (-σ) := by rw [hpow]
    have hsum_bd : ∑' m : ℕ, hyp2F1Term a b c 1 m * (1 - (1 - ε) ^ m) ≤ (C₀ * ε) * S₁ := by
      calc ∑' m : ℕ, hyp2F1Term a b c 1 m * (1 - (1 - ε) ^ m)
          ≤ ∑' m : ℕ, (C₀ * ε) * ((m + 1 : ℕ) : ℝ) ^ (-σ) := by
            refine Summable.tsum_le_tsum hterm_le ?_ (hS1_summ.mul_left _)
            rw [hdiff_eq]
            exact hu_summable.sub (hz_summable r)
        _ = (C₀ * ε) * S₁ := tsum_mul_left
    have hexp_mono : Real.exp (-2 * r) ≤ Real.exp (-γ * r) :=
      Real.exp_le_exp.mpr (by nlinarith)
    calc ∑' m : ℕ, hyp2F1Term a b c 1 m * (1 - (1 - ε) ^ m)
        ≤ (C₀ * ε) * S₁ := hsum_bd
      _ ≤ (C₀ * (4 * Real.exp (-2 * r))) * S₁ :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left (hsech_ub r) (le_of_lt hC₀_pos)) hS₁_nn
      _ = 4 * C₀ * S₁ * Real.exp (-2 * r) := by ring
      _ ≤ 4 * C₀ * S₁ * Real.exp (-γ * r) :=
          mul_le_mul_of_nonneg_left hexp_mono (by positivity)
  · have hσ_lt1 : σ < 1 := by
      rcases hρ_case with hρ1 | hρ32
      · dsimp [σ]; linarith
      · exfalso; apply hσ1; dsimp [σ]; linarith
    set K_head : ℝ := C₀ / (1 - σ)
    set K_tail : ℝ := C₀ * (2 : ℝ) ^ σ / σ
    have hKh_nn : 0 ≤ K_head := by positivity
    have hKt_nn : 0 ≤ K_tail := by positivity
    refine ⟨(K_head + K_tail) * (4 : ℝ) ^ σ, by positivity, ?_⟩
    intro r hr
    set ε : ℝ := ((Real.cosh r) ^ 2)⁻¹
    have hε_pos : 0 < ε := by positivity
    have hε1 : ε ≤ 1 :=
      inv_le_one_of_one_le₀ (by nlinarith [Real.cosh_sq_sub_sinh_sq r, sq_nonneg (Real.sinh r)])
    set N : ℕ := Nat.floor (ε⁻¹)
    have hN_ge1 : 1 ≤ N :=
      Nat.le_floor (show ((1 : ℕ) : ℝ) ≤ ε⁻¹ by simpa using (one_le_inv₀ hε_pos).mpr hε1)
    have hN_le : (N : ℝ) ≤ ε⁻¹ := Nat.floor_le (by positivity)
    have hN_gt : ε⁻¹ < (N : ℝ) + 1 := Nat.lt_floor_add_one _
    have hN_ge_half : ε⁻¹ / 2 ≤ (N : ℝ) := by
      have hN1 : (1 : ℝ) ≤ (N : ℝ) := Nat.one_le_cast.mpr hN_ge1
      linarith
    have hN_pos : (0 : ℝ) < (N : ℝ) := by positivity
    have hdiff_eq : (fun m : ℕ => hyp2F1Term a b c 1 m * (1 - (1 - ε) ^ m)) =
        (fun m : ℕ => hyp2F1Term a b c 1 m - hyp2F1Term a b c ((Real.tanh r) ^ 2) m) := by
      ext m
      rw [show (Real.tanh r) ^ 2 = 1 - ε by linarith [hsech r], hyp2F1Term_eq_mul_pow a b c (1 - ε) m]
      ring
    have hdiff_summ : Summable (fun m : ℕ => hyp2F1Term a b c 1 m * (1 - (1 - ε) ^ m)) := by
      rw [hdiff_eq]
      exact hu_summable.sub (hz_summable r)
    have hsub : hyp2F1 a b c 1 - hyp2F1 a b c ((Real.tanh r) ^ 2) =
        ∑' m : ℕ, hyp2F1Term a b c 1 m * (1 - (1 - ε) ^ m) := by
      unfold hyp2F1
      rw [← Summable.tsum_sub hu_summable (hz_summable r), ← hdiff_eq]
    rw [hsub, ← Summable.sum_add_tsum_nat_add N hdiff_summ]
    have hhead : ∑ m ∈ Finset.range N, hyp2F1Term a b c 1 m * (1 - (1 - ε) ^ m) ≤
        K_head * ε ^ σ := by
      have h1 : ∑ m ∈ Finset.range N, hyp2F1Term a b c 1 m * (1 - (1 - ε) ^ m) ≤
          C₀ * ε * ∑ m ∈ Finset.range N, ((m + 1 : ℕ) : ℝ) ^ (-σ) := by
        rw [Finset.mul_sum]
        refine Finset.sum_le_sum ?_
        intro m _
        have hpow : ((m + 1 : ℕ) : ℝ) ^ (-(1 + σ)) * ((m + 1 : ℕ) : ℝ) =
            ((m + 1 : ℕ) : ℝ) ^ (-σ) := by
          conv_rhs => rw [show -σ = -(1 + σ) + 1 by ring]
          rw [Real.rpow_add (by positivity), Real.rpow_one]
        have h1sub : 1 - (1 - ε) ^ m ≤ ((m + 1 : ℕ) : ℝ) * ε := by
          have := one_sub_pow_le_mul ε (le_of_lt hε_pos) hε1 m
          push_cast; nlinarith
        have h1sub_nn : 0 ≤ 1 - (1 - ε) ^ m := by
          have : (1 - ε) ^ m ≤ 1 := pow_le_one₀ (by linarith) (by linarith)
          linarith
        calc hyp2F1Term a b c 1 m * (1 - (1 - ε) ^ m)
            ≤ (C₀ * ((m + 1 : ℕ) : ℝ) ^ (-(1 + σ))) * (((m + 1 : ℕ) : ℝ) * ε) :=
              mul_le_mul (hdecay m) h1sub h1sub_nn (by positivity)
          _ = C₀ * ε * (((m + 1 : ℕ) : ℝ) ^ (-(1 + σ)) * ((m + 1 : ℕ) : ℝ)) := by ring
          _ = C₀ * ε * ((m + 1 : ℕ) : ℝ) ^ (-σ) := by rw [hpow]
      have htel_head : (1 - σ) * ∑ m ∈ Finset.range N, ((m + 1 : ℕ) : ℝ) ^ (-σ) ≤
          (N : ℝ) ^ (1 - σ) := by
        rw [Finset.mul_sum]
        calc ∑ m ∈ Finset.range N, (1 - σ) * ((m + 1 : ℕ) : ℝ) ^ (-σ)
            ≤ ∑ m ∈ Finset.range N, (((m + 1 : ℕ) : ℝ) ^ (1 - σ) - (m : ℝ) ^ (1 - σ)) :=
              Finset.sum_le_sum (fun m _ => mvt_rpow_one_sub_sigma hσ_pos hσ_lt1 m)
          _ = (N : ℝ) ^ (1 - σ) - ((0 : ℕ) : ℝ) ^ (1 - σ) :=
              Finset.sum_range_sub (fun m : ℕ => (m : ℝ) ^ (1 - σ)) N
          _ = (N : ℝ) ^ (1 - σ) := by
              simp [Real.zero_rpow (show 1 - σ ≠ 0 by linarith)]
      have hsum_le : ∑ m ∈ Finset.range N, ((m + 1 : ℕ) : ℝ) ^ (-σ) ≤
          (N : ℝ) ^ (1 - σ) / (1 - σ) := (le_div_iff₀' (by linarith)).mpr htel_head
      have hN_pow : (N : ℝ) ^ (1 - σ) ≤ (ε⁻¹) ^ (1 - σ) :=
        Real.rpow_le_rpow (Nat.cast_nonneg N) hN_le (by linarith)
      have hε_alg : ε * (ε⁻¹) ^ (1 - σ) = ε ^ σ := by
        rw [Real.inv_rpow (le_of_lt hε_pos), ← Real.rpow_neg (le_of_lt hε_pos),
            ← Real.rpow_one_add' (le_of_lt hε_pos) (by linarith)]
        congr 1; ring
      calc ∑ m ∈ Finset.range N, hyp2F1Term a b c 1 m * (1 - (1 - ε) ^ m)
          ≤ C₀ * ε * ∑ m ∈ Finset.range N, ((m + 1 : ℕ) : ℝ) ^ (-σ) := h1
        _ ≤ C₀ * ε * ((N : ℝ) ^ (1 - σ) / (1 - σ)) :=
            mul_le_mul_of_nonneg_left hsum_le (by positivity)
        _ ≤ C₀ * ε * ((ε⁻¹) ^ (1 - σ) / (1 - σ)) := by
            refine mul_le_mul_of_nonneg_left ?_ (by positivity)
            exact div_le_div_of_nonneg_right hN_pow (by linarith)
        _ = (C₀ / (1 - σ)) * (ε * (ε⁻¹) ^ (1 - σ)) := by ring
        _ = K_head * ε ^ σ := by rw [hε_alg]
    have htail : ∑' j : ℕ, hyp2F1Term a b c 1 (j + N) * (1 - (1 - ε) ^ (j + N)) ≤
        K_tail * ε ^ σ := by
      have hp_tail_summ : Summable (fun j : ℕ => ((j + N + 1 : ℕ) : ℝ) ^ (-(1 + σ))) := by
        have h1 : Summable (fun m : ℕ => ((m : ℝ) ^ (1 + σ))⁻¹) :=
          Real.summable_nat_rpow_inv.mpr (by linarith)
        have h2 : Summable (fun j : ℕ => (((j + N + 1 : ℕ) : ℝ) ^ (1 + σ))⁻¹) :=
          h1.comp_injective (add_left_injective (N + 1))
        have h3 : (fun j : ℕ => ((j + N + 1 : ℕ) : ℝ) ^ (-(1 + σ))) =
            (fun j : ℕ => (((j + N + 1 : ℕ) : ℝ) ^ (1 + σ))⁻¹) := by
          ext j; rw [Real.rpow_neg (by positivity)]
        rw [h3]; exact h2
      have h1 : ∑' j : ℕ, hyp2F1Term a b c 1 (j + N) * (1 - (1 - ε) ^ (j + N)) ≤
          C₀ * ∑' j : ℕ, ((j + N + 1 : ℕ) : ℝ) ^ (-(1 + σ)) := by
        rw [← tsum_mul_left]
        refine Summable.tsum_le_tsum ?_ (hdiff_summ.comp_injective (add_left_injective N))
          (hp_tail_summ.mul_left C₀)
        intro j
        have h1sub_le : 1 - (1 - ε) ^ (j + N) ≤ 1 := by
          have : 0 ≤ (1 - ε) ^ (j + N) := pow_nonneg (by linarith) _
          linarith
        calc hyp2F1Term a b c 1 (j + N) * (1 - (1 - ε) ^ (j + N))
            ≤ hyp2F1Term a b c 1 (j + N) * 1 :=
              mul_le_mul_of_nonneg_left h1sub_le (hu_nn _)
          _ = hyp2F1Term a b c 1 (j + N) := mul_one _
          _ ≤ C₀ * ((j + N + 1 : ℕ) : ℝ) ^ (-(1 + σ)) := hdecay (j + N)
      have htail_sum : ∑' j : ℕ, ((j + N + 1 : ℕ) : ℝ) ^ (-(1 + σ)) ≤ (N : ℝ) ^ (-σ) / σ := by
        have hpartial : ∀ M : ℕ, ∑ j ∈ Finset.range M, ((j + N + 1 : ℕ) : ℝ) ^ (-(1 + σ)) ≤
            (N : ℝ) ^ (-σ) / σ := by
          intro M
          rw [le_div_iff₀' hσ_pos, Finset.mul_sum]
          calc ∑ j ∈ Finset.range M, σ * ((j + N + 1 : ℕ) : ℝ) ^ (-(1 + σ))
              ≤ ∑ j ∈ Finset.range M, (((j + N : ℕ) : ℝ) ^ (-σ) - ((j + N + 1 : ℕ) : ℝ) ^ (-σ)) :=
                Finset.sum_le_sum (fun j _ => mvt_rpow_neg_sigma hσ_pos (j + N) (by omega))
            _ = (N : ℝ) ^ (-σ) - ((M + N : ℕ) : ℝ) ^ (-σ) := by
                have hsub_tel := Finset.sum_range_sub' (fun j : ℕ => ((j + N : ℕ) : ℝ) ^ (-σ)) M
                have hcongr : ∑ j ∈ Finset.range M, (((j + N : ℕ) : ℝ) ^ (-σ) - ((j + N + 1 : ℕ) : ℝ) ^ (-σ)) =
                    ∑ j ∈ Finset.range M, (((j + N : ℕ) : ℝ) ^ (-σ) - (((j + 1) + N : ℕ) : ℝ) ^ (-σ)) := by
                  refine Finset.sum_congr rfl ?_
                  intro j _
                  have hnat : j + N + 1 = j + 1 + N := by omega
                  rw [hnat]
                rw [hcongr, hsub_tel, Nat.zero_add]
            _ ≤ (N : ℝ) ^ (-σ) := by
                linarith [Real.rpow_nonneg (Nat.cast_nonneg (M + N)) (-σ)]
        exact hp_tail_summ.tsum_le_of_sum_range_le hpartial
      have hN_inv : (N : ℝ) ^ (-σ) ≤ (2 : ℝ) ^ σ * ε ^ σ := by
        rw [Real.rpow_neg (le_of_lt hN_pos)]
        have h1 : (ε⁻¹ / 2) ^ σ ≤ (N : ℝ) ^ σ :=
          Real.rpow_le_rpow (by positivity) hN_ge_half (le_of_lt hσ_pos)
        calc ((N : ℝ) ^ σ)⁻¹ ≤ ((ε⁻¹ / 2) ^ σ)⁻¹ := inv_anti₀ (by positivity) h1
          _ = (2 : ℝ) ^ σ * ε ^ σ := by
            rw [Real.div_rpow (by positivity) (by norm_num) σ,
                Real.inv_rpow (le_of_lt hε_pos), inv_div, div_inv_eq_mul, mul_comm]
      calc ∑' j : ℕ, hyp2F1Term a b c 1 (j + N) * (1 - (1 - ε) ^ (j + N))
          ≤ C₀ * ∑' j : ℕ, ((j + N + 1 : ℕ) : ℝ) ^ (-(1 + σ)) := h1
        _ ≤ C₀ * ((N : ℝ) ^ (-σ) / σ) := mul_le_mul_of_nonneg_left htail_sum (le_of_lt hC₀_pos)
        _ ≤ C₀ * ((2 : ℝ) ^ σ * ε ^ σ / σ) := by
            refine mul_le_mul_of_nonneg_left ?_ (le_of_lt hC₀_pos)
            exact div_le_div_of_nonneg_right hN_inv (le_of_lt hσ_pos)
        _ = K_tail * ε ^ σ := by dsimp [K_tail]; ring
    have hε_pow : ε ^ σ ≤ (4 : ℝ) ^ σ * Real.exp (-γ * r) := by
      have h1 : ε ^ σ ≤ (4 * Real.exp (-2 * r)) ^ σ :=
        Real.rpow_le_rpow (le_of_lt hε_pos) (hsech_ub r) (le_of_lt hσ_pos)
      rw [Real.mul_rpow (by norm_num) (le_of_lt (Real.exp_pos _)),
          ← Real.exp_mul, show -2 * r * σ = -(2 * σ) * r by ring] at h1
      have h2 : Real.exp (-(2 * σ) * r) ≤ Real.exp (-γ * r) :=
        Real.exp_le_exp.mpr (by nlinarith)
      exact le_trans h1 (mul_le_mul_of_nonneg_left h2 (Real.rpow_nonneg (by norm_num) _))
    calc ∑ m ∈ Finset.range N, hyp2F1Term a b c 1 m * (1 - (1 - ε) ^ m) +
          ∑' j : ℕ, hyp2F1Term a b c 1 (j + N) * (1 - (1 - ε) ^ (j + N))
        ≤ K_head * ε ^ σ + K_tail * ε ^ σ := add_le_add hhead htail
      _ = (K_head + K_tail) * ε ^ σ := by ring
      _ ≤ (K_head + K_tail) * ((4 : ℝ) ^ σ * Real.exp (-γ * r)) :=
          mul_le_mul_of_nonneg_left hε_pow (by positivity)
      _ = (K_head + K_tail) * (4 : ℝ) ^ σ * Real.exp (-γ * r) := by ring

private lemma hyp2F1_unified_core (a b c ρ δ t : ℝ)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 < c) (hcab : 0 < c - a * b)
    (hρ : 1 ≤ ρ) (hρ_case : ρ = 1 ∨ 3 / 2 ≤ ρ) (hδ : δ < 1 / 4) (ht0 : 0 ≤ t) (ht : t ≤ δ)
    (hσ_eq : c - a - b = ρ - t)
    (hzero_a : t = 0 → a = 0) :
    (∀ m : ℕ, ∀ r : ℝ, 0 ≤ hyp2F1Term a b c ((Real.tanh r) ^ 2) m) ∧
    (∀ r : ℝ, 0 ≤ r →
      Real.exp (-t * r) ≤ (Real.cosh r) ^ (-t) ∧
      (Real.cosh r) ^ (-t) ≤ (Real.cosh r) ^ (-t) * hyp2F1 a b c ((Real.tanh r) ^ 2) ∧
      0 < (Real.cosh r) ^ (-t) * hyp2F1 a b c ((Real.tanh r) ^ 2) ∧
      Real.exp (t * r) * ((Real.cosh r) ^ (-t) * hyp2F1 a b c ((Real.tanh r) ^ 2)) ≤
        (2 : ℝ) ^ t * hyp2F1 a b c 1) ∧
    0 < (2 : ℝ) ^ t * hyp2F1 a b c 1 ∧
    Filter.Tendsto
      (fun r => Real.exp (t * r) * ((Real.cosh r) ^ (-t) * hyp2F1 a b c ((Real.tanh r) ^ 2)))
      Filter.atTop (nhds ((2 : ℝ) ^ t * hyp2F1 a b c 1)) ∧
    ∃ C : ℝ, 0 ≤ C ∧ ∀ r : ℝ, 0 ≤ r →
      |(Real.cosh r) ^ (-t) * hyp2F1 a b c ((Real.tanh r) ^ 2) -
          (2 : ℝ) ^ t * hyp2F1 a b c 1 * Real.exp (-t * r)| ≤
        C * Real.exp (-(t + min 2 (2 * ρ - 2 * δ)) * r) := by
  set σ : ℝ := c - a - b
  have hσ_pos : 0 < σ := by dsimp [σ]; linarith
  have hσ_gt : 3 / 4 < σ := by dsimp [σ]; linarith
  obtain ⟨C₀, hC₀_pos, hdecay⟩ := hyp2F1_term_decay_bound a b c ha hb hc hcab hσ_pos
  have hu_nn : ∀ m : ℕ, 0 ≤ hyp2F1Term a b c 1 m := by
    intro m
    unfold hyp2F1Term
    rw [one_pow, mul_one]
    exact div_nonneg (mul_nonneg (pochhammerR_nonneg ha m) (pochhammerR_nonneg hb m))
      (le_of_lt (mul_pos (pochhammerR_pos' hc m) (Nat.cast_pos.mpr (Nat.factorial_pos m))))
  have hu_summable : Summable (fun m => hyp2F1Term a b c 1 m) := by
    have hp_summ : Summable (fun m : ℕ => C₀ * ((m + 1 : ℕ) : ℝ) ^ (-(1 + σ))) := by
      have h1 : Summable (fun m : ℕ => ((m : ℝ) ^ (1 + σ))⁻¹) :=
        Real.summable_nat_rpow_inv.mpr (by linarith)
      have h2 : Summable (fun m : ℕ => (((m + 1 : ℕ) : ℝ) ^ (1 + σ))⁻¹) :=
        h1.comp_injective Nat.succ_injective
      have h3 : (fun m : ℕ => C₀ * ((m + 1 : ℕ) : ℝ) ^ (-(1 + σ))) =
          (fun m : ℕ => C₀ * (((m + 1 : ℕ) : ℝ) ^ (1 + σ))⁻¹) := by
        ext m; rw [Real.rpow_neg (by positivity)]
      rw [h3]
      exact h2.mul_left C₀
    exact Summable.of_nonneg_of_le hu_nn hdecay hp_summ
  have htanh_sq_le : ∀ r : ℝ, (Real.tanh r) ^ 2 ≤ 1 := by
    intro r
    have hch : 0 < Real.cosh r := Real.cosh_pos r
    rw [Real.tanh_eq_sinh_div_cosh, div_pow, div_le_one (pow_pos hch 2)]
    have hcs := Real.cosh_sq_sub_sinh_sq r
    linarith
  have hterm_nn : ∀ m : ℕ, ∀ r : ℝ, 0 ≤ hyp2F1Term a b c ((Real.tanh r) ^ 2) m := by
    intro m r
    rw [hyp2F1Term_eq_mul_pow]
    exact mul_nonneg (hu_nn m) (pow_nonneg (sq_nonneg _) m)
  have hz_summable : ∀ r : ℝ, Summable (fun m => hyp2F1Term a b c ((Real.tanh r) ^ 2) m) := by
    intro r
    refine Summable.of_nonneg_of_le (fun m => hterm_nn m r) (fun m => ?_) hu_summable
    rw [hyp2F1Term_eq_mul_pow]
    exact mul_le_of_le_one_right (hu_nn m) (pow_le_one₀ (sq_nonneg _) (htanh_sq_le r))
  have hhyp_ge_one : ∀ r : ℝ, 1 ≤ hyp2F1 a b c ((Real.tanh r) ^ 2) := by
    intro r
    unfold hyp2F1
    calc (1 : ℝ) = hyp2F1Term a b c ((Real.tanh r) ^ 2) 0 := (hyp2F1Term_zero _ _ _ _).symm
      _ ≤ ∑' m, hyp2F1Term a b c ((Real.tanh r) ^ 2) m :=
        Summable.le_tsum (hz_summable r) 0 (fun m _ => hterm_nn m r)
  have hhyp1_ge_one : 1 ≤ hyp2F1 a b c 1 := by
    unfold hyp2F1
    calc (1 : ℝ) = hyp2F1Term a b c 1 0 := (hyp2F1Term_zero _ _ _ _).symm
      _ ≤ ∑' m, hyp2F1Term a b c 1 m :=
        Summable.le_tsum hu_summable 0 (fun m _ => hu_nn m)
  have hhyp_le_one : ∀ r : ℝ, hyp2F1 a b c ((Real.tanh r) ^ 2) ≤ hyp2F1 a b c 1 := by
    intro r
    unfold hyp2F1
    refine Summable.tsum_le_tsum (fun m => ?_) (hz_summable r) hu_summable
    rw [hyp2F1Term_eq_mul_pow]
    exact mul_le_of_le_one_right (hu_nn m) (pow_le_one₀ (sq_nonneg _) (htanh_sq_le r))
  have hcosh_le : ∀ r : ℝ, 0 ≤ r → Real.cosh r ≤ Real.exp r := by
    intro r hr
    rw [Real.cosh_eq]
    have h1 : Real.exp (-r) ≤ Real.exp r := Real.exp_le_exp.mpr (by linarith)
    linarith
  have hcosh_ge : ∀ r : ℝ, Real.exp r / 2 ≤ Real.cosh r := by
    intro r
    rw [Real.cosh_eq]
    linarith [Real.exp_pos (-r)]
  have hcosh_rpow_lb : ∀ r : ℝ, 0 ≤ r → Real.exp (-t * r) ≤ (Real.cosh r) ^ (-t) := by
    intro r hr
    have h1 : (Real.cosh r) ^ t ≤ (Real.exp r) ^ t :=
      Real.rpow_le_rpow (le_of_lt (Real.cosh_pos r)) (hcosh_le r hr) ht0
    rw [Real.rpow_neg (le_of_lt (Real.cosh_pos r)),
        show -t * r = -(t * r) by ring, Real.exp_neg,
        show Real.exp (t * r) = (Real.exp r) ^ t by rw [← Real.exp_mul]; congr 1; ring]
    exact inv_anti₀ (Real.rpow_pos_of_pos (Real.cosh_pos r) t) h1
  have hcosh_rpow_ub : ∀ r : ℝ, Real.exp (t * r) * (Real.cosh r) ^ (-t) ≤ (2 : ℝ) ^ t := by
    intro r
    have hch : 0 < Real.cosh r := Real.cosh_pos r
    have h1 : (Real.exp r / 2) ^ t ≤ (Real.cosh r) ^ t :=
      Real.rpow_le_rpow (by positivity) (hcosh_ge r) ht0
    rw [Real.div_rpow (le_of_lt (Real.exp_pos r)) (by norm_num) t] at h1
    rw [Real.rpow_neg (le_of_lt hch), ← div_eq_mul_inv,
        show Real.exp (t * r) = (Real.exp r) ^ t by rw [← Real.exp_mul]; congr 1; ring]
    rw [div_le_iff₀ (Real.rpow_pos_of_pos hch t)]
    have h2 := mul_le_mul_of_nonneg_left h1 (Real.rpow_nonneg (by norm_num : (0 : ℝ) ≤ 2) t)
    rwa [mul_div_cancel₀ _ (ne_of_gt (Real.rpow_pos_of_pos (by norm_num : (0 : ℝ) < 2) t))] at h2
  have hlead_pos : 0 < (2 : ℝ) ^ t * hyp2F1 a b c 1 :=
    mul_pos (Real.rpow_pos_of_pos (by norm_num) t) (lt_of_lt_of_le zero_lt_one hhyp1_ge_one)
  -- Quantitative remainder bound
  have hquant : ∃ C : ℝ, 0 ≤ C ∧ ∀ r : ℝ, 0 ≤ r →
      |(Real.cosh r) ^ (-t) * hyp2F1 a b c ((Real.tanh r) ^ 2) -
          (2 : ℝ) ^ t * hyp2F1 a b c 1 * Real.exp (-t * r)| ≤
        C * Real.exp (-(t + min 2 (2 * ρ - 2 * δ)) * r) := by
    set γ : ℝ := min 2 (2 * ρ - 2 * δ)
    have hγ_le2 : γ ≤ 2 := min_le_left _ _
    have hγ_le2σ : γ ≤ 2 * σ := by
      calc γ ≤ 2 * ρ - 2 * δ := min_le_right _ _
        _ ≤ 2 * (ρ - t) := by linarith
        _ = 2 * σ := by dsimp [σ]; linarith
    -- First handle t = 0 directly (error is identically 0!)
    rcases eq_or_lt_of_le ht0 with rfl | ht_pos
    · have ha0 : a = 0 := hzero_a rfl
      have hhyp_eq : ∀ z : ℝ, hyp2F1 a b c z = 1 := by
        intro z
        unfold hyp2F1
        rw [tsum_eq_single 0]
        · exact hyp2F1Term_zero _ _ _ _
        · intro m hm
          obtain ⟨m', rfl⟩ := Nat.exists_eq_succ_of_ne_zero hm
          have hp0 : pochhammerR a (m' + 1) = 0 := by
            unfold pochhammerR
            rw [Finset.prod_range_succ']
            simp [ha0]
          simp [hyp2F1Term, hp0]
      refine ⟨0, le_refl 0, ?_⟩
      intro r _
      simp [hhyp_eq]
    -- Now t > 0: bound both parts of the difference
    -- Part 1: |(cosh r)^{-t} - 2^t e^{-tr}| ≤ 2^t * t * e^{-(t+2)r}
    have hpart1 : ∀ r : ℝ, 0 ≤ r →
        |(Real.cosh r) ^ (-t) - (2 : ℝ) ^ t * Real.exp (-t * r)| ≤
          (2 : ℝ) ^ t * t * Real.exp (-(t + 2) * r) := by
      intro r hr
      have hch : 0 < Real.cosh r := Real.cosh_pos r
      have hfac : Real.cosh r = Real.exp r / 2 * (1 + Real.exp (-2 * r)) := by
        rw [Real.cosh_eq]
        have : Real.exp r * Real.exp (-2 * r) = Real.exp (-r) := by
          rw [← Real.exp_add]; congr 1; ring
        linarith
      have hrew : (Real.cosh r) ^ (-t) =
          (2 : ℝ) ^ t * Real.exp (-t * r) * (1 + Real.exp (-2 * r)) ^ (-t) := by
        rw [hfac, Real.mul_rpow (by positivity) (by positivity),
            Real.div_rpow (le_of_lt (Real.exp_pos r)) (by norm_num) (-t),
            Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2),
            div_inv_eq_mul,
            show (Real.exp r) ^ (-t) = Real.exp (-t * r) by rw [← Real.exp_mul]; congr 1; ring]
        ring
      have h1sub : 0 ≤ 1 - (1 + Real.exp (-2 * r)) ^ (-t) ∧
          1 - (1 + Real.exp (-2 * r)) ^ (-t) ≤ t * Real.exp (-2 * r) := by
        set u : ℝ := Real.exp (-2 * r)
        have hu_pos : 0 < u := Real.exp_pos _
        have hlt1 : (1 : ℝ) < 1 + u := by linarith
        have hcont : ContinuousOn (fun s : ℝ => s ^ (-t)) (Set.Icc 1 (1 + u)) := by
          intro s hs
          exact (Real.continuousAt_rpow_const s (-t) (Or.inl (by linarith [hs.1]))).continuousWithinAt
        have hdiff : ∀ s ∈ Set.Ioo 1 (1 + u),
            HasDerivAt (fun s' : ℝ => s' ^ (-t)) ((-t) * s ^ (-t - 1)) s := by
          intro s hs
          exact Real.hasDerivAt_rpow_const (Or.inl (by linarith [hs.1]))
        obtain ⟨ξ, hξ, hslope⟩ := exists_hasDerivAt_eq_slope (fun s : ℝ => s ^ (-t))
          (fun s => (-t) * s ^ (-t - 1)) hlt1 hcont hdiff
        have hden : (1 + u) - 1 = u := by ring
        rw [hden, Real.one_rpow] at hslope
        have hval : 1 - (1 + u) ^ (-t) = t * ξ ^ (-t - 1) * u := by
          have := (eq_div_iff (ne_of_gt hu_pos)).mp hslope
          linarith
        have hξ1 : 1 ≤ ξ := le_of_lt hξ.1
        have hξpow_nn : 0 ≤ ξ ^ (-t - 1) := Real.rpow_nonneg (by linarith) _
        have hξpow_le : ξ ^ (-t - 1) ≤ 1 := by
          rw [show -t - 1 = -(t + 1) by ring, Real.rpow_neg (by linarith)]
          exact inv_le_one_of_one_le₀ (Real.one_le_rpow hξ1 (by linarith))
        have hmul : t * ξ ^ (-t - 1) * u ≤ t * 1 * u :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hξpow_le (le_of_lt ht_pos)) (le_of_lt hu_pos)
        exact ⟨by rw [hval]; positivity, by rw [hval]; linarith⟩
      rw [hrew, show (2 : ℝ) ^ t * Real.exp (-t * r) * (1 + Real.exp (-2 * r)) ^ (-t) -
          (2 : ℝ) ^ t * Real.exp (-t * r) =
          -((2 : ℝ) ^ t * Real.exp (-t * r) * (1 - (1 + Real.exp (-2 * r)) ^ (-t))) by ring,
          abs_neg, abs_of_nonneg (by
            have : 0 ≤ (2 : ℝ) ^ t := Real.rpow_nonneg (by norm_num) t
            exact mul_nonneg (mul_nonneg this (le_of_lt (Real.exp_pos _))) h1sub.1)]
      have hexp_mul : Real.exp (-t * r) * Real.exp (-2 * r) = Real.exp (-(t + 2) * r) := by
        rw [← Real.exp_add]; congr 1; ring
      have h2t_nn : 0 ≤ (2 : ℝ) ^ t := Real.rpow_nonneg (by norm_num) t
      calc (2 : ℝ) ^ t * Real.exp (-t * r) * (1 - (1 + Real.exp (-2 * r)) ^ (-t))
          ≤ (2 : ℝ) ^ t * Real.exp (-t * r) * (t * Real.exp (-2 * r)) :=
            mul_le_mul_of_nonneg_left h1sub.2 (mul_nonneg h2t_nn (le_of_lt (Real.exp_pos _)))
        _ = (2 : ℝ) ^ t * t * Real.exp (-(t + 2) * r) := by rw [← hexp_mul]; ring
    -- Part 2: 0 ≤ hyp2F1 a b c 1 - hyp2F1 a b c (tanh² r) ≤ C2 * exp(-γ r)
    have hpart2 : ∃ C₂ : ℝ, 0 ≤ C₂ ∧ ∀ r : ℝ, 0 ≤ r →
        hyp2F1 a b c 1 - hyp2F1 a b c ((Real.tanh r) ^ 2) ≤ C₂ * Real.exp (-γ * r) :=
      hyp2F1_tail_decay a b c ρ δ t C₀ hC₀_pos hρ_case hδ ht_pos ht hσ_eq hσ_pos hdecay hu_nn hu_summable hz_summable
    -- Combine Part 1 and Part 2
    rcases hpart2 with ⟨C₂, hC₂_nn, hC₂⟩
    refine ⟨(2 : ℝ) ^ t * t * hyp2F1 a b c 1 + (2 : ℝ) ^ t * C₂, by
      have := le_trans zero_le_one hhyp1_ge_one; positivity, ?_⟩
    intro r hr
    have h2t_nn : 0 ≤ (2 : ℝ) ^ t := Real.rpow_nonneg (by norm_num) t
    have hdiff_split : (Real.cosh r) ^ (-t) * hyp2F1 a b c ((Real.tanh r) ^ 2) -
        (2 : ℝ) ^ t * hyp2F1 a b c 1 * Real.exp (-t * r) =
        ((Real.cosh r) ^ (-t) - (2 : ℝ) ^ t * Real.exp (-t * r)) * hyp2F1 a b c 1 -
        (Real.cosh r) ^ (-t) * (hyp2F1 a b c 1 - hyp2F1 a b c ((Real.tanh r) ^ 2)) := by ring
    rw [hdiff_split]
    have htri := abs_sub
      (((Real.cosh r) ^ (-t) - (2 : ℝ) ^ t * Real.exp (-t * r)) * hyp2F1 a b c 1)
      ((Real.cosh r) ^ (-t) * (hyp2F1 a b c 1 - hyp2F1 a b c ((Real.tanh r) ^ 2)))
    have hA : |((Real.cosh r) ^ (-t) - (2 : ℝ) ^ t * Real.exp (-t * r)) * hyp2F1 a b c 1| ≤
        (2 : ℝ) ^ t * t * hyp2F1 a b c 1 * Real.exp (-(t + γ) * r) := by
      rw [abs_mul, abs_of_nonneg (le_trans zero_le_one hhyp1_ge_one)]
      have h1 := mul_le_mul_of_nonneg_right (hpart1 r hr) (le_trans zero_le_one hhyp1_ge_one)
      have h2 : Real.exp (-(t + 2) * r) ≤ Real.exp (-(t + γ) * r) :=
        Real.exp_le_exp.mpr (by nlinarith)
      calc |(Real.cosh r) ^ (-t) - (2 : ℝ) ^ t * Real.exp (-t * r)| * hyp2F1 a b c 1
          ≤ (2 : ℝ) ^ t * t * Real.exp (-(t + 2) * r) * hyp2F1 a b c 1 := h1
        _ = (2 : ℝ) ^ t * t * hyp2F1 a b c 1 * Real.exp (-(t + 2) * r) := by ring
        _ ≤ (2 : ℝ) ^ t * t * hyp2F1 a b c 1 * Real.exp (-(t + γ) * r) := by
          have : 0 ≤ (2 : ℝ) ^ t * t * hyp2F1 a b c 1 := by
            have := le_trans zero_le_one hhyp1_ge_one; positivity
          exact mul_le_mul_of_nonneg_left h2 this
    have hB : |(Real.cosh r) ^ (-t) * (hyp2F1 a b c 1 - hyp2F1 a b c ((Real.tanh r) ^ 2))| ≤
        (2 : ℝ) ^ t * C₂ * Real.exp (-(t + γ) * r) := by
      have hch_rpow_nn : 0 ≤ (Real.cosh r) ^ (-t) := Real.rpow_nonneg (le_of_lt (Real.cosh_pos r)) _
      have hsub_nn : 0 ≤ hyp2F1 a b c 1 - hyp2F1 a b c ((Real.tanh r) ^ 2) :=
        sub_nonneg.mpr (hhyp_le_one r)
      rw [abs_of_nonneg (mul_nonneg hch_rpow_nn hsub_nn)]
      have hch_ub : (Real.cosh r) ^ (-t) ≤ (2 : ℝ) ^ t * Real.exp (-t * r) := by
        have h1 := hcosh_rpow_ub r
        have h2 := mul_le_mul_of_nonneg_left h1 (le_of_lt (Real.exp_pos (-t * r)))
        have hcancel : Real.exp (-t * r) * Real.exp (t * r) = 1 := by
          rw [← Real.exp_add]; simp
        calc (Real.cosh r) ^ (-t)
            = (Real.exp (-t * r) * Real.exp (t * r)) * (Real.cosh r) ^ (-t) := by rw [hcancel, one_mul]
          _ = Real.exp (-t * r) * (Real.exp (t * r) * (Real.cosh r) ^ (-t)) := by ring
          _ ≤ Real.exp (-t * r) * (2 : ℝ) ^ t := h2
          _ = (2 : ℝ) ^ t * Real.exp (-t * r) := by ring
      have hexp_mul : Real.exp (-t * r) * Real.exp (-γ * r) = Real.exp (-(t + γ) * r) := by
        rw [← Real.exp_add]; congr 1; ring
      calc (Real.cosh r) ^ (-t) * (hyp2F1 a b c 1 - hyp2F1 a b c ((Real.tanh r) ^ 2))
          ≤ ((2 : ℝ) ^ t * Real.exp (-t * r)) * (C₂ * Real.exp (-γ * r)) :=
            mul_le_mul hch_ub (hC₂ r hr) hsub_nn (by positivity)
        _ = (2 : ℝ) ^ t * C₂ * Real.exp (-(t + γ) * r) := by rw [← hexp_mul]; ring
    have hsum_add : ((2 : ℝ) ^ t * t * hyp2F1 a b c 1 + (2 : ℝ) ^ t * C₂) * Real.exp (-(t + γ) * r) =
        (2 : ℝ) ^ t * t * hyp2F1 a b c 1 * Real.exp (-(t + γ) * r) +
        (2 : ℝ) ^ t * C₂ * Real.exp (-(t + γ) * r) := by ring
    linarith [hA, hB, htri, hsum_add]
  -- Now deduce Tendsto from hquant!
  refine ⟨hterm_nn, ?_, hlead_pos, ?_, hquant⟩
  · intro r hr
    have hch_rpow_pos : 0 < (Real.cosh r) ^ (-t) := Real.rpow_pos_of_pos (Real.cosh_pos r) _
    refine ⟨hcosh_rpow_lb r hr, ?_, ?_, ?_⟩
    · exact le_mul_of_one_le_right (le_of_lt hch_rpow_pos) (hhyp_ge_one r)
    · exact mul_pos hch_rpow_pos (lt_of_lt_of_le zero_lt_one (hhyp_ge_one r))
    · rw [← mul_assoc]
      exact mul_le_mul (hcosh_rpow_ub r) (hhyp_le_one r)
        (le_trans zero_le_one (hhyp_ge_one r)) (Real.rpow_nonneg (by norm_num) t)
  · rcases hquant with ⟨C, hC_nn, hC⟩
    have hγ_pos : 0 < min 2 (2 * ρ - 2 * δ) := lt_min (by norm_num) (by linarith)
    rw [Metric.tendsto_atTop]
    intro η hη
    rcases exp_sub_growth_bound 1 Nat.zero_lt_one (min 2 (2 * ρ - 2 * δ)) hγ_pos η hη C hC_nn with
      ⟨R, hR0, hR⟩
    refine ⟨R, ?_⟩
    intro r hr
    have hr0 : 0 ≤ r := le_trans hR0 hr
    rw [Real.dist_eq]
    have hrew : Real.exp (t * r) * ((Real.cosh r) ^ (-t) * hyp2F1 a b c ((Real.tanh r) ^ 2)) -
        (2 : ℝ) ^ t * hyp2F1 a b c 1 =
        Real.exp (t * r) * ((Real.cosh r) ^ (-t) * hyp2F1 a b c ((Real.tanh r) ^ 2) -
          (2 : ℝ) ^ t * hyp2F1 a b c 1 * Real.exp (-t * r)) := by
      have h1 : Real.exp (t * r) * Real.exp (-t * r) = 1 := by rw [← Real.exp_add]; simp
      calc Real.exp (t * r) * ((Real.cosh r) ^ (-t) * hyp2F1 a b c ((Real.tanh r) ^ 2)) -
            (2 : ℝ) ^ t * hyp2F1 a b c 1
          = Real.exp (t * r) * ((Real.cosh r) ^ (-t) * hyp2F1 a b c ((Real.tanh r) ^ 2)) -
            (2 : ℝ) ^ t * hyp2F1 a b c 1 * (Real.exp (t * r) * Real.exp (-t * r)) := by rw [h1, mul_one]
        _ = Real.exp (t * r) * ((Real.cosh r) ^ (-t) * hyp2F1 a b c ((Real.tanh r) ^ 2) -
            (2 : ℝ) ^ t * hyp2F1 a b c 1 * Real.exp (-t * r)) := by ring
    rw [hrew, abs_mul, abs_of_pos (Real.exp_pos _)]
    have hmul := mul_le_mul_of_nonneg_left (hC r hr0) (le_of_lt (Real.exp_pos (t * r)))
    have hexp_cancel : Real.exp (t * r) * Real.exp (-(t + min 2 (2 * ρ - 2 * δ)) * r) =
        Real.exp (-min 2 (2 * ρ - 2 * δ) * r) := by
      rw [← Real.exp_add]; congr 1; ring
    have hbound : Real.exp (t * r) * |(Real.cosh r) ^ (-t) * hyp2F1 a b c ((Real.tanh r) ^ 2) -
        (2 : ℝ) ^ t * hyp2F1 a b c 1 * Real.exp (-t * r)| ≤
        C * Real.exp (-min 2 (2 * ρ - 2 * δ) * r) := by
      calc _ ≤ Real.exp (t * r) * (C * Real.exp (-(t + min 2 (2 * ρ - 2 * δ)) * r)) := hmul
        _ = C * (Real.exp (t * r) * Real.exp (-(t + min 2 (2 * ρ - 2 * δ)) * r)) := by ring
        _ = C * Real.exp (-min 2 (2 * ρ - 2 * δ) * r) := by rw [hexp_cancel]
    have h1 := hR r hr
    have h1r : (1 : ℝ) ≤ (1 + r) ^ ((1 : ℕ) : ℝ)⁻¹ := by
      simp only [Nat.cast_one, inv_one, Real.rpow_one]; linarith
    have hle2 : C * Real.exp (-min 2 (2 * ρ - 2 * δ) * r) ≤
        C * (1 + r) ^ ((1 : ℕ) : ℝ)⁻¹ * Real.exp (-min 2 (2 * ρ - 2 * δ) * r) := by
      have : C ≤ C * (1 + r) ^ ((1 : ℕ) : ℝ)⁻¹ := le_mul_of_one_le_right hC_nn h1r
      exact mul_le_mul_of_nonneg_right this (le_of_lt (Real.exp_pos _))
    exact lt_of_le_of_lt (le_trans hbound hle2) h1

/-- Proposition 4.2(2) — Family A (`Spin(n, 1)`, `n ≥ 3`). -/
theorem hypergeometric_familyA_proved (n : ℕ) (hn : 3 ≤ n) (δ t : ℝ)
    (hδ : δ < 1 / 4) (ht0 : 0 ≤ t) (ht : t ≤ δ) :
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
        C * Real.exp (-(t + min 2 (((n : ℝ) - 1) - 2 * δ)) * r) := by
  have hnR : (3 : ℝ) ≤ (n : ℝ) := Nat.ofNat_le_cast.mpr hn
  have hρ_case : ((n : ℝ) - 1) / 2 = 1 ∨ 3 / 2 ≤ ((n : ℝ) - 1) / 2 := by
    rcases eq_or_lt_of_le hn with rfl | hgt
    · left; norm_num
    · right
      have h4 : (4 : ℝ) ≤ (n : ℝ) := Nat.ofNat_le_cast.mpr hgt
      linarith
  have hcore := hyp2F1_unified_core (t / 2) ((t + 1) / 2) ((n : ℝ) / 2) (((n : ℝ) - 1) / 2) δ t
    (by linarith) (by linarith) (by linarith) (by nlinarith)
    (by linarith) hρ_case hδ ht0 ht (by ring) (fun h => by linarith)
  simpa only [phiFamilyA, leadingConstA, show 2 * (((n : ℝ) - 1) / 2) - 2 * δ = ((n : ℝ) - 1) - 2 * δ by ring]
    using hcore

/-- Proposition 4.2(2) — Family B (`SU~(n, 1)`, `n ≥ 1`). -/
theorem hypergeometric_familyB_proved (n : ℕ) (hn : 1 ≤ n) (δ α t : ℝ)
    (hδ : δ < 1 / 4) (hα : |α| ≤ t) (ht : t ≤ δ) :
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
        C * Real.exp (-(t + min 2 (2 * (n : ℝ) - 2 * δ)) * r) := by
  have hnR : (1 : ℝ) ≤ (n : ℝ) := Nat.one_le_cast.mpr hn
  have ht0 : 0 ≤ t := le_trans (abs_nonneg α) hα
  have hρ_case : (n : ℝ) = 1 ∨ 3 / 2 ≤ (n : ℝ) := by
    rcases eq_or_lt_of_le hn with rfl | hgt
    · left; norm_num
    · right
      have h2 : (2 : ℝ) ≤ (n : ℝ) := Nat.ofNat_le_cast.mpr hgt
      linarith
  have hcore := hyp2F1_unified_core ((t - |α|) / 2) ((t + |α|) / 2) (n : ℝ) (n : ℝ) δ t
    (by linarith) (by linarith [abs_nonneg α]) (by linarith)
    (by nlinarith [abs_nonneg α])
    hnR hρ_case hδ ht0 ht (by ring) (fun h => by linarith [abs_nonneg α])
  simpa only [phiFamilyB, leadingConstB] using hcore

/-- Asymptotic parameter identification (Appendix A, Step 5). -/
theorem asymptotic_exponent_unique_proved (t₁ t₂ c₁ c₂ : ℝ) (hc₁ : 0 < c₁) (hc₂ : 0 < c₂)
    (f : ℝ → ℝ)
    (h₁ : Filter.Tendsto (fun r => Real.exp (t₁ * r) * f r) Filter.atTop (nhds c₁))
    (h₂ : Filter.Tendsto (fun r => Real.exp (t₂ * r) * f r) Filter.atTop (nhds c₂)) :
    t₁ = t₂ := by
  by_contra hne
  wlog hlt : t₁ < t₂ generalizing t₁ t₂ c₁ c₂
  · exact this t₂ t₁ c₂ c₁ hc₂ hc₁ h₂ h₁ (Ne.symm hne) (lt_of_le_of_ne (le_of_not_gt hlt) (Ne.symm hne))
  have hdiv : Filter.Tendsto (fun r => (Real.exp (t₁ * r) * f r) / (Real.exp (t₂ * r) * f r))
      Filter.atTop (nhds (c₁ / c₂)) := h₁.div h₂ (ne_of_gt hc₂)
  have hpos_ev : ∀ᶠ r in Filter.atTop, 0 < Real.exp (t₂ * r) * f r :=
    h₂.eventually (Ioi_mem_nhds hc₂)
  have heq_ev : (fun r => (Real.exp (t₁ * r) * f r) / (Real.exp (t₂ * r) * f r)) =ᶠ[Filter.atTop]
      (fun r => Real.exp (-(t₂ - t₁) * r)) := by
    filter_upwards [hpos_ev] with r hr
    have hf_ne : f r ≠ 0 := by
      intro hf0; rw [hf0, mul_zero] at hr; exact lt_irrefl 0 hr
    rw [mul_div_mul_right _ _ hf_ne, ← Real.exp_sub]
    congr 1; ring
  have hlim_zero : Filter.Tendsto (fun r => Real.exp (-(t₂ - t₁) * r)) Filter.atTop (nhds 0) := by
    have h := tendsto_poly_exp_zero 1 Nat.zero_lt_one (t₂ - t₁) (by linarith) 1 zero_le_one
    rw [Metric.tendsto_atTop] at h ⊢
    intro η hη
    rcases h η hη with ⟨R, hR⟩
    refine ⟨max 0 R, ?_⟩
    intro r hr
    have hr0 : 0 ≤ r := le_trans (le_max_left _ _) hr
    have hrR : R ≤ r := le_trans (le_max_right _ _) hr
    have h1 := hR r hrR
    rw [Real.dist_eq, sub_zero, abs_of_pos (Real.exp_pos _)]
    have h1r : (1 : ℝ) ≤ (1 + r) ^ ((1 : ℕ) : ℝ)⁻¹ := by
      simp only [Nat.cast_one, inv_one, Real.rpow_one]; linarith
    have hle : Real.exp (-(t₂ - t₁) * r) ≤
        1 * (1 + r) ^ ((1 : ℕ) : ℝ)⁻¹ * Real.exp (-(t₂ - t₁) * r) := by
      rw [one_mul]; exact le_mul_of_one_le_left (le_of_lt (Real.exp_pos _)) h1r
    have h1' : 1 * (1 + r) ^ ((1 : ℕ) : ℝ)⁻¹ * Real.exp (-(t₂ - t₁) * r) < η := by
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at h1
      exact h1
    exact lt_of_le_of_lt hle h1'
  have hlim_pos : Filter.Tendsto (fun r => Real.exp (-(t₂ - t₁) * r)) Filter.atTop (nhds (c₁ / c₂)) :=
    hdiv.congr' heq_ev
  have heq0 : c₁ / c₂ = 0 := tendsto_nhds_unique hlim_pos hlim_zero
  exact ne_of_gt (div_pos hc₁ hc₂) heq0

/-! ### Measure-Theoretic Exact Tensor-Product Additivity Engine (Proposition 4.3) -/

private lemma measure_exp_exclusion
    (k : ℕ) (hk : 0 < k) (a δ s β K M : ℝ) (ha : 0 ≤ a) (hsβ : s < β) (hK : 0 ≤ K) (_hM : 0 ≤ M)
    (φ : ℝ → ℝ → ℝ) (ν : Measure ℝ) [IsFiniteMeasure ν]
    (hφ_meas : ∀ r, 0 ≤ r → Measurable (fun t => φ t r))
    (hφ_lb : ∀ t ∈ Set.Ico a δ, ∀ r, 0 ≤ r → Real.exp (-t * r) ≤ φ t r)
    (hφ_ub : ∀ t ∈ Set.Ico a δ, ∀ r, 0 ≤ r → Real.exp (t * r) * φ t r ≤ M)
    (A S : Set ℝ) (hA_meas : MeasurableSet A) (hS_meas : MeasurableSet S)
    (hA_sub : A ⊆ Set.Ico a δ) (hS_sub : S ⊆ A) (hS_le : ∀ t ∈ S, t ≤ s)
    (hupper : ∀ r : ℝ, 0 ≤ r →
      (∫ t in A, φ t r ∂ν) ≤ K * (1 + r) ^ ((k : ℝ)⁻¹) * Real.exp (-β * r)) :
    ν S = 0 := by
  by_contra hne
  have hfin : ν S ≠ ⊤ := measure_ne_top ν S
  have hpos : 0 < (ν S).toReal := ENNReal.toReal_pos hne hfin
  rcases exp_sub_growth_bound k hk (β - s) (by linarith) (ν S).toReal hpos K hK with ⟨R, hR0, hR⟩
  have hbound : K * (1 + R) ^ ((k : ℝ)⁻¹) * Real.exp (-β * R) < (ν S).toReal * Real.exp (-s * R) := by
    have h1 := hR R (le_refl R)
    have hmul := mul_lt_mul_of_pos_right h1 (Real.exp_pos (-s * R))
    have hexp : Real.exp (-(β - s) * R) * Real.exp (-s * R) = Real.exp (-β * R) := by
      rw [← Real.exp_add]; congr 1; ring
    calc K * (1 + R) ^ ((k : ℝ)⁻¹) * Real.exp (-β * R)
        = K * (1 + R) ^ ((k : ℝ)⁻¹) * Real.exp (-(β - s) * R) * Real.exp (-s * R) := by
          rw [← hexp]; ring
      _ < (ν S).toReal * Real.exp (-s * R) := hmul
  have hintA : IntegrableOn (fun t => φ t R) A ν := by
    refine Integrable.mono' (integrable_const M) ((hφ_meas R hR0).aestronglyMeasurable) ?_
    filter_upwards [ae_restrict_mem hA_meas] with t ht
    have htI := hA_sub ht
    have hnn : 0 ≤ φ t R := le_trans (le_of_lt (Real.exp_pos _)) (hφ_lb t htI R hR0)
    rw [Real.norm_eq_abs, abs_of_nonneg hnn]
    have h1 : Real.exp (t * R) * φ t R ≤ M := hφ_ub t htI R hR0
    have h2 : 1 ≤ Real.exp (t * R) := Real.one_le_exp (mul_nonneg (le_trans ha htI.1) hR0)
    nlinarith
  have hmono_set : (∫ t in S, φ t R ∂ν) ≤ (∫ t in A, φ t R ∂ν) := by
    refine setIntegral_mono_set hintA ?_ (Filter.Eventually.of_forall hS_sub)
    filter_upwards [ae_restrict_mem hA_meas] with t ht
    exact le_trans (le_of_lt (Real.exp_pos _)) (hφ_lb t (hA_sub ht) R hR0)
  have hmono_fn : (∫ _t in S, Real.exp (-s * R) ∂ν) ≤ (∫ t in S, φ t R ∂ν) := by
    refine setIntegral_mono_on (integrableOn_const (measure_lt_top ν S).ne)
      (hintA.mono_set hS_sub) hS_meas ?_
    intro t ht
    have hts : t ≤ s := hS_le t ht
    have hexp : Real.exp (-s * R) ≤ Real.exp (-t * R) := Real.exp_le_exp.mpr (by nlinarith)
    exact le_trans hexp (hφ_lb t (hA_sub (hS_sub ht)) R hR0)
  have hconst_int : (∫ _t in S, Real.exp (-s * R) ∂ν) = (ν S).toReal * Real.exp (-s * R) := by
    simp [Measure.real_def, smul_eq_mul]
  rw [hconst_int] at hmono_fn
  linarith [hmono_fn, hmono_set, hupper R hR0, hbound]

/-- Proposition 4.3 (`prop:additivity`): exact measure-theoretic tensor-product additivity modulo
the `F_k` remainder. -/
theorem measure_additivity_engine_proved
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
      ν (Set.Ioo (t₁ + t₂) δ) = 0) := by
  have hint_Ico : ∀ r : ℝ, 0 ≤ r → IntegrableOn (fun t => φ t r) (Set.Ico a δ) ν := by
    intro r hr
    refine Integrable.mono' (integrable_const M) ((hφ_meas r hr).aestronglyMeasurable) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ico] with t ht
    have hnn : 0 ≤ φ t r := le_trans (le_of_lt (Real.exp_pos _)) (hφ_lb t ht r hr)
    rw [Real.norm_eq_abs, abs_of_nonneg hnn]
    have h1 := hφ_ub t ht r hr
    have h2 : 1 ≤ Real.exp (t * r) := Real.one_le_exp (mul_nonneg (le_trans ha ht.1) hr)
    nlinarith
  have h1r_ge : ∀ r : ℝ, 0 ≤ r → (1 : ℝ) ≤ (1 + r) ^ ((k : ℝ)⁻¹) := fun r hr =>
    Real.one_le_rpow (by linarith) (by positivity)
  refine ⟨?_, ?_⟩
  · -- Case 1: δ ≤ t₁ + t₂
    intro hge
    have hupper : ∀ r : ℝ, 0 ≤ r →
        (∫ t in Set.Ico a δ, φ t r ∂ν) ≤ (|Cw| + D + B) * (1 + r) ^ ((k : ℝ)⁻¹) * Real.exp (-δ * r) := by
      intro r hr
      have hψ := hψ_decomp r hr
      have h1 := (abs_le.mp (hψ_asymp r hr)).2
      have h2 := (abs_le.mp (hR r hr)).1
      have he1 : Real.exp (-(t₁ + t₂) * r) ≤ Real.exp (-δ * r) := Real.exp_le_exp.mpr (by nlinarith)
      have he2 : Real.exp (-(t₁ + t₂ + 1) * r) ≤ Real.exp (-δ * r) := Real.exp_le_exp.mpr (by nlinarith)
      have hCw_le : Cw * Real.exp (-(t₁ + t₂) * r) ≤ |Cw| * Real.exp (-δ * r) := by
        calc Cw * Real.exp (-(t₁ + t₂) * r) ≤ |Cw| * Real.exp (-(t₁ + t₂) * r) :=
              mul_le_mul_of_nonneg_right (le_abs_self Cw) (le_of_lt (Real.exp_pos _))
          _ ≤ |Cw| * Real.exp (-δ * r) := mul_le_mul_of_nonneg_left he1 (abs_nonneg Cw)
      have hD_le : D * Real.exp (-(t₁ + t₂ + 1) * r) ≤ D * Real.exp (-δ * r) :=
        mul_le_mul_of_nonneg_left he2 hD
      have h1r := h1r_ge r hr
      have hsum : (|Cw| + D) * Real.exp (-δ * r) ≤ (|Cw| + D) * (1 + r) ^ ((k : ℝ)⁻¹) * Real.exp (-δ * r) := by
        have : |Cw| + D ≤ (|Cw| + D) * (1 + r) ^ ((k : ℝ)⁻¹) :=
          le_mul_of_one_le_right (by positivity) h1r
        exact mul_le_mul_of_nonneg_right this (le_of_lt (Real.exp_pos _))
      linarith
    have hunion : Set.Ico a δ = ⋃ m : ℕ, Set.Ico a (δ - (δ - a) / ((m : ℝ) + 2)) := by
      ext x
      simp only [Set.mem_Ico, Set.mem_iUnion]
      constructor
      · intro ⟨hax, hxδ⟩
        obtain ⟨m, hm⟩ := exists_nat_gt ((δ - a) / (δ - x))
        refine ⟨m, hax, ?_⟩
        have hpos1 : 0 < δ - x := by linarith
        have hpos2 : 0 < (m : ℝ) + 2 := by positivity
        have h1 : (δ - a) / (δ - x) < (m : ℝ) + 2 := by linarith
        have h2 : δ - a < ((m : ℝ) + 2) * (δ - x) := (div_lt_iff₀ hpos1).mp h1
        have h3 : (δ - a) / ((m : ℝ) + 2) < δ - x := (div_lt_iff₀ hpos2).mpr (by linarith)
        linarith
      · rintro ⟨m, hax, hx⟩
        have : 0 < (δ - a) / ((m : ℝ) + 2) := div_pos (by linarith) (by positivity)
        exact ⟨hax, by linarith⟩
    rw [hunion]
    refine measure_iUnion_null ?_
    intro m
    set s : ℝ := δ - (δ - a) / ((m : ℝ) + 2)
    have hsδ : s < δ := by
      have : 0 < (δ - a) / ((m : ℝ) + 2) := div_pos (by linarith) (by positivity)
      linarith
    exact measure_exp_exclusion k hk a δ s δ (|Cw| + D + B) M ha hsδ (by positivity) hM
      φ ν hφ_meas hφ_lb hφ_ub (Set.Ico a δ) (Set.Ico a s) measurableSet_Ico measurableSet_Ico
      (Set.Subset.refl _) (Set.Ico_subset_Ico_right (le_of_lt hsδ)) (fun _ ht => le_of_lt ht.2)
      hupper
  · -- Case 2: a ≤ t₁ + t₂ < δ
    intro hat hlt
    set t0 : ℝ := t₁ + t₂
    have ht0_mem : t0 ∈ Set.Ico a δ := ⟨hat, hlt⟩
    -- Step 2a: ν (Ico a t0) = 0
    have hbelow : ν (Set.Ico a t0) = 0 := by
      rcases eq_or_lt_of_le hat with hat_eq | hat_lt
      · simp [hat_eq]
      · have hupper : ∀ r : ℝ, 0 ≤ r →
            (∫ t in Set.Ico a δ, φ t r ∂ν) ≤ (|Cw| + D + B) * (1 + r) ^ ((k : ℝ)⁻¹) * Real.exp (-t0 * r) := by
          intro r hr
          have hψ := hψ_decomp r hr
          have h1 := (abs_le.mp (hψ_asymp r hr)).2
          have h2 := (abs_le.mp (hR r hr)).1
          have he1 : Real.exp (-(t0 + 1) * r) ≤ Real.exp (-t0 * r) := Real.exp_le_exp.mpr (by nlinarith)
          have he2 : Real.exp (-δ * r) ≤ Real.exp (-t0 * r) := Real.exp_le_exp.mpr (by nlinarith)
          have hCw_le : Cw * Real.exp (-t0 * r) ≤ |Cw| * Real.exp (-t0 * r) :=
            mul_le_mul_of_nonneg_right (le_abs_self Cw) (le_of_lt (Real.exp_pos _))
          have hD_le : D * Real.exp (-(t0 + 1) * r) ≤ D * Real.exp (-t0 * r) :=
            mul_le_mul_of_nonneg_left he1 hD
          have hB_le : B * (1 + r) ^ ((k : ℝ)⁻¹) * Real.exp (-δ * r) ≤
              B * (1 + r) ^ ((k : ℝ)⁻¹) * Real.exp (-t0 * r) :=
            mul_le_mul_of_nonneg_left he2 (by positivity)
          have hsum : (|Cw| + D) * Real.exp (-t0 * r) ≤
              (|Cw| + D) * (1 + r) ^ ((k : ℝ)⁻¹) * Real.exp (-t0 * r) :=
            mul_le_mul_of_nonneg_right (le_mul_of_one_le_right (by positivity) (h1r_ge r hr))
              (le_of_lt (Real.exp_pos _))
          linarith
        have hunion : Set.Ico a t0 = ⋃ m : ℕ, Set.Ico a (t0 - (t0 - a) / ((m : ℝ) + 2)) := by
          ext x
          simp only [Set.mem_Ico, Set.mem_iUnion]
          constructor
          · intro ⟨hax, hxt0⟩
            obtain ⟨m, hm⟩ := exists_nat_gt ((t0 - a) / (t0 - x))
            refine ⟨m, hax, ?_⟩
            have h1 : (t0 - a) / (t0 - x) < (m : ℝ) + 2 := by linarith
            have h2 : t0 - a < ((m : ℝ) + 2) * (t0 - x) := (div_lt_iff₀ (by linarith)).mp h1
            have h3 : (t0 - a) / ((m : ℝ) + 2) < t0 - x := (div_lt_iff₀ (by positivity)).mpr (by linarith)
            linarith
          · rintro ⟨m, hax, hx⟩
            have : 0 < (t0 - a) / ((m : ℝ) + 2) := div_pos (by linarith) (by positivity)
            exact ⟨hax, by linarith⟩
        rw [hunion]
        refine measure_iUnion_null ?_
        intro m
        set s : ℝ := t0 - (t0 - a) / ((m : ℝ) + 2)
        have hst0 : s < t0 := by
          have : 0 < (t0 - a) / ((m : ℝ) + 2) := div_pos (by linarith) (by positivity)
          linarith
        exact measure_exp_exclusion k hk a δ s t0 (|Cw| + D + B) M ha hst0 (by positivity) hM
          φ ν hφ_meas hφ_lb hφ_ub (Set.Ico a δ) (Set.Ico a s) measurableSet_Ico measurableSet_Ico
          (Set.Subset.refl _) (Set.Ico_subset_Ico_right (le_of_lt (lt_trans hst0 hlt)))
          (fun _ ht => le_of_lt ht.2) hupper
    -- Step 2b: Atom mass (ν {t0}).toReal = Cw / c t0 via dominated convergence on Ico t0 δ
    have hsplit_int : ∀ r : ℝ, 0 ≤ r →
        (∫ t in Set.Ico a δ, φ t r ∂ν) = (∫ t in Set.Ico t0 δ, φ t r ∂ν) := by
      intro r hr
      have hun : Set.Ico a δ = Set.Ico a t0 ∪ Set.Ico t0 δ := (Set.Ico_union_Ico_eq_Ico hat (le_of_lt hlt)).symm
      have hdisj : Disjoint (Set.Ico a t0) (Set.Ico t0 δ) := Set.Ico_disjoint_Ico_same
      rw [hun, setIntegral_union hdisj measurableSet_Ico
        ((hint_Ico r hr).mono_set (Set.Ico_subset_Ico_right (le_of_lt hlt)))
        ((hint_Ico r hr).mono_set (Set.Ico_subset_Ico_left hat))]
      rw [setIntegral_measure_zero _ hbelow, zero_add]
    have hatom : (ν {t0}).toReal = Cw / c t0 := by
      set μ : Measure ℝ := ν.restrict (Set.Ico t0 δ)
      have hμ_fin : IsFiniteMeasure μ := inferInstance
      let F : ℕ → ℝ → ℝ := fun n t => Real.exp (t0 * (n : ℝ)) * φ t (n : ℝ)
      let G : ℝ → ℝ := Set.indicator {t0} (fun _ => c t0)
      have hF_meas : ∀ n : ℕ, AEStronglyMeasurable (F n) μ := fun n =>
        (measurable_const.mul (hφ_meas (n : ℝ) (Nat.cast_nonneg n))).aestronglyMeasurable
      have hF_bound : ∀ n : ℕ, ∀ᵐ t ∂μ, ‖F n t‖ ≤ M := by
        intro n
        filter_upwards [ae_restrict_mem measurableSet_Ico] with t ht
        have htI : t ∈ Set.Ico a δ := ⟨le_trans hat ht.1, ht.2⟩
        have hnn : 0 ≤ F n t := mul_nonneg (le_of_lt (Real.exp_pos _))
          (le_trans (le_of_lt (Real.exp_pos _)) (hφ_lb t htI (n : ℝ) (Nat.cast_nonneg n)))
        rw [Real.norm_eq_abs, abs_of_nonneg hnn]
        have h1 : Real.exp (t0 * (n : ℝ)) ≤ Real.exp (t * (n : ℝ)) :=
          Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right ht.1 (Nat.cast_nonneg n))
        have h2 := hφ_ub t htI (n : ℝ) (Nat.cast_nonneg n)
        have hφ_nn : 0 ≤ φ t (n : ℝ) :=
          le_trans (le_of_lt (Real.exp_pos _)) (hφ_lb t htI (n : ℝ) (Nat.cast_nonneg n))
        exact le_trans (mul_le_mul_of_nonneg_right h1 hφ_nn) h2
      have hF_lim : ∀ᵐ t ∂μ, Filter.Tendsto (fun n : ℕ => F n t) Filter.atTop (nhds (G t)) := by
        filter_upwards [ae_restrict_mem measurableSet_Ico] with t ht
        have htI : t ∈ Set.Ico a δ := ⟨le_trans hat ht.1, ht.2⟩
        by_cases hteq : t = t0
        · rw [hteq]
          simp only [G, Set.indicator_of_mem (Set.mem_singleton t0)]
          exact (hφ_lim t0 ht0_mem).comp tendsto_natCast_atTop_atTop
        · have ht_gt : t0 < t := lt_of_le_of_ne ht.1 (Ne.symm hteq)
          simp only [G, Set.indicator_of_notMem (Set.notMem_singleton_iff.mpr hteq)]
          refine squeeze_zero (g := fun n : ℕ => M * Real.exp (-(t - t0) * (n : ℝ)))
            (fun n => mul_nonneg (le_of_lt (Real.exp_pos _))
            (le_trans (le_of_lt (Real.exp_pos _)) (hφ_lb t htI (n : ℝ) (Nat.cast_nonneg n))))
            (fun n => ?_) ?_
          · have h1 := hφ_ub t htI (n : ℝ) (Nat.cast_nonneg n)
            have hexp : Real.exp (t0 * (n : ℝ)) = Real.exp (-(t - t0) * (n : ℝ)) * Real.exp (t * (n : ℝ)) := by
              rw [← Real.exp_add]; congr 1; ring
            calc F n t = Real.exp (-(t - t0) * (n : ℝ)) * (Real.exp (t * (n : ℝ)) * φ t (n : ℝ)) := by
                  dsimp [F]; rw [hexp, mul_assoc]
              _ ≤ Real.exp (-(t - t0) * (n : ℝ)) * M :=
                  mul_le_mul_of_nonneg_left h1 (le_of_lt (Real.exp_pos _))
              _ = M * Real.exp (-(t - t0) * (n : ℝ)) := by ring
          · have hzero := (tendsto_poly_exp_zero 1 Nat.zero_lt_one (t - t0) (by linarith) M hM).comp
              tendsto_natCast_atTop_atTop
            refine squeeze_zero (fun n => by positivity) (fun n => ?_) hzero
            have h1r : (1 : ℝ) ≤ (1 + (n : ℝ)) ^ ((1 : ℕ) : ℝ)⁻¹ := by
              simp only [Nat.cast_one, inv_one, Real.rpow_one]; linarith [Nat.cast_nonneg (α := ℝ) n]
            have : M ≤ M * (1 + (n : ℝ)) ^ ((1 : ℕ) : ℝ)⁻¹ := le_mul_of_one_le_right hM h1r
            exact mul_le_mul_of_nonneg_right this (le_of_lt (Real.exp_pos _))
      have hdct : Filter.Tendsto (fun n : ℕ => ∫ t, F n t ∂μ) Filter.atTop (nhds (∫ t, G t ∂μ)) :=
        tendsto_integral_of_dominated_convergence (fun _ => M) hF_meas (integrable_const M) hF_bound hF_lim
      have hG_int : (∫ t, G t ∂μ) = (ν {t0}).toReal * c t0 := by
        dsimp [G, μ]
        rw [integral_indicator (measurableSet_singleton t0), setIntegral_const, smul_eq_mul,
            Measure.real_def, Measure.restrict_apply (measurableSet_singleton t0),
            Set.singleton_inter_of_mem (Set.left_mem_Ico.mpr hlt)]
      rw [hG_int] at hdct
      have hF_eq : ∀ n : ℕ, (∫ t, F n t ∂μ) =
          Real.exp (t0 * (n : ℝ)) * (ψ (n : ℝ) - R (n : ℝ)) := by
        intro n
        dsimp [F, μ]
        rw [integral_const_mul, ← hsplit_int (n : ℝ) (Nat.cast_nonneg n),
            hψ_decomp (n : ℝ) (Nat.cast_nonneg n)]
        ring
      have hlim_Cw : Filter.Tendsto (fun n : ℕ => Real.exp (t0 * (n : ℝ)) * (ψ (n : ℝ) - R (n : ℝ)))
          Filter.atTop (nhds Cw) := by
        have hdiff_zero : Filter.Tendsto
            (fun n : ℕ => Real.exp (t0 * (n : ℝ)) * (ψ (n : ℝ) - R (n : ℝ)) - Cw)
            Filter.atTop (nhds 0) := by
          refine squeeze_zero_norm
            (a := fun n : ℕ => (D + B) * (1 + (n : ℝ)) ^ ((k : ℝ)⁻¹) * Real.exp (-(δ - t0) * (n : ℝ))) ?_ ?_
          · intro n
            have hn0 : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
            have hrew : Real.exp (t0 * (n : ℝ)) * (ψ (n : ℝ) - R (n : ℝ)) - Cw =
                Real.exp (t0 * (n : ℝ)) * (ψ (n : ℝ) - Cw * Real.exp (-t0 * (n : ℝ))) -
                Real.exp (t0 * (n : ℝ)) * R (n : ℝ) := by
              have h1 : Real.exp (t0 * (n : ℝ)) * Real.exp (-t0 * (n : ℝ)) = 1 := by
                rw [← Real.exp_add]; simp
              calc Real.exp (t0 * (n : ℝ)) * (ψ (n : ℝ) - R (n : ℝ)) - Cw
                  = Real.exp (t0 * (n : ℝ)) * (ψ (n : ℝ) - R (n : ℝ)) -
                      Cw * (Real.exp (t0 * (n : ℝ)) * Real.exp (-t0 * (n : ℝ))) := by rw [h1, mul_one]
                _ = _ := by ring
            rw [Real.norm_eq_abs, hrew]
            have htri := abs_sub
              (Real.exp (t0 * (n : ℝ)) * (ψ (n : ℝ) - Cw * Real.exp (-t0 * (n : ℝ))))
              (Real.exp (t0 * (n : ℝ)) * R (n : ℝ))
            have hA : |Real.exp (t0 * (n : ℝ)) * (ψ (n : ℝ) - Cw * Real.exp (-t0 * (n : ℝ)))| ≤
                D * (1 + (n : ℝ)) ^ ((k : ℝ)⁻¹) * Real.exp (-(δ - t0) * (n : ℝ)) := by
              rw [abs_mul, abs_of_pos (Real.exp_pos _)]
              have h1 := mul_le_mul_of_nonneg_left (hψ_asymp (n : ℝ) hn0) (le_of_lt (Real.exp_pos (t0 * (n : ℝ))))
              have hexp : Real.exp (t0 * (n : ℝ)) * Real.exp (-(t0 + 1) * (n : ℝ)) = Real.exp (-1 * (n : ℝ)) := by
                rw [← Real.exp_add]; congr 1; ring
              have hexp2 : Real.exp (-1 * (n : ℝ)) ≤ Real.exp (-(δ - t0) * (n : ℝ)) :=
                Real.exp_le_exp.mpr (by nlinarith)
              calc Real.exp (t0 * (n : ℝ)) * |ψ (n : ℝ) - Cw * Real.exp (-t0 * (n : ℝ))|
                  ≤ Real.exp (t0 * (n : ℝ)) * (D * Real.exp (-(t0 + 1) * (n : ℝ))) := h1
                _ = D * (Real.exp (t0 * (n : ℝ)) * Real.exp (-(t0 + 1) * (n : ℝ))) := by ring
                _ = D * Real.exp (-1 * (n : ℝ)) := by rw [hexp]
                _ ≤ D * Real.exp (-(δ - t0) * (n : ℝ)) := mul_le_mul_of_nonneg_left hexp2 hD
                _ ≤ D * (1 + (n : ℝ)) ^ ((k : ℝ)⁻¹) * Real.exp (-(δ - t0) * (n : ℝ)) :=
                  mul_le_mul_of_nonneg_right (le_mul_of_one_le_right hD (h1r_ge (n : ℝ) hn0))
                    (le_of_lt (Real.exp_pos _))
            have hB' : |Real.exp (t0 * (n : ℝ)) * R (n : ℝ)| ≤
                B * (1 + (n : ℝ)) ^ ((k : ℝ)⁻¹) * Real.exp (-(δ - t0) * (n : ℝ)) := by
              rw [abs_mul, abs_of_pos (Real.exp_pos _)]
              have h1 := mul_le_mul_of_nonneg_left (hR (n : ℝ) hn0) (le_of_lt (Real.exp_pos (t0 * (n : ℝ))))
              have hexp : Real.exp (t0 * (n : ℝ)) * Real.exp (-δ * (n : ℝ)) = Real.exp (-(δ - t0) * (n : ℝ)) := by
                rw [← Real.exp_add]; congr 1; ring
              calc Real.exp (t0 * (n : ℝ)) * |R (n : ℝ)|
                  ≤ Real.exp (t0 * (n : ℝ)) * (B * (1 + (n : ℝ)) ^ ((k : ℝ)⁻¹) * Real.exp (-δ * (n : ℝ))) := h1
                _ = B * (1 + (n : ℝ)) ^ ((k : ℝ)⁻¹) * (Real.exp (t0 * (n : ℝ)) * Real.exp (-δ * (n : ℝ))) := by ring
                _ = B * (1 + (n : ℝ)) ^ ((k : ℝ)⁻¹) * Real.exp (-(δ - t0) * (n : ℝ)) := by rw [hexp]
            have hadd : (D + B) * (1 + (n : ℝ)) ^ ((k : ℝ)⁻¹) * Real.exp (-(δ - t0) * (n : ℝ)) =
                D * (1 + (n : ℝ)) ^ ((k : ℝ)⁻¹) * Real.exp (-(δ - t0) * (n : ℝ)) +
                B * (1 + (n : ℝ)) ^ ((k : ℝ)⁻¹) * Real.exp (-(δ - t0) * (n : ℝ)) := by ring
            linarith
          · exact (tendsto_poly_exp_zero k hk (δ - t0) (by linarith) (D + B) (by linarith)).comp
              tendsto_natCast_atTop_atTop
        have hadd := hdiff_zero.add (tendsto_const_nhds (x := Cw))
        simpa using hadd
      have hmul_eq : (ν {t0}).toReal * c t0 = Cw := by
        have hdct' : Filter.Tendsto (fun n : ℕ => Real.exp (t0 * (n : ℝ)) * (ψ (n : ℝ) - R (n : ℝ)))
            Filter.atTop (nhds ((ν {t0}).toReal * c t0)) := by
          simpa only [hF_eq] using hdct
        exact tendsto_nhds_unique hdct' hlim_Cw
      exact (eq_div_iff (ne_of_gt (hc_pos t0 ht0_mem))).mpr hmul_eq
    -- Step 2c: ν (Ioo t0 δ) = 0
    have habove : ν (Set.Ioo t0 δ) = 0 := by
      rcases hφ_err t0 ht0_mem with ⟨C₁, hC₁_nn, hC₁⟩
      set a0 : ℝ := (ν {t0}).toReal
      have ha0_nn : 0 ≤ a0 := ENNReal.toReal_nonneg
      have ha0_c : a0 * c t0 = Cw := by
        rw [hatom, div_mul_cancel₀ _ (ne_of_gt (hc_pos t0 ht0_mem))]
      have hupper : ∀ r : ℝ, 0 ≤ r →
          (∫ t in Set.Ioo t0 δ, φ t r ∂ν) ≤
            (D + a0 * C₁ + B) * (1 + r) ^ ((k : ℝ)⁻¹) * Real.exp (-δ * r) := by
        intro r hr
        have hun : Set.Ico t0 δ = {t0} ∪ Set.Ioo t0 δ := by
          ext x
          simp only [Set.mem_Ico, Set.mem_union, Set.mem_singleton_iff, Set.mem_Ioo]
          constructor
          · intro hx
            rcases eq_or_lt_of_le hx.1 with rfl | hgt
            · exact Or.inl rfl
            · exact Or.inr ⟨hgt, hx.2⟩
          · rintro (rfl | hx)
            · exact ⟨le_refl _, hlt⟩
            · exact ⟨le_of_lt hx.1, hx.2⟩
        have hdisj : Disjoint ({t0} : Set ℝ) (Set.Ioo t0 δ) := by
          rw [Set.disjoint_singleton_left]; simp
        have hint_t0δ : IntegrableOn (fun t => φ t r) (Set.Ico t0 δ) ν :=
          (hint_Ico r hr).mono_set (Set.Ico_subset_Ico_left hat)
        have hsplit2 : (∫ t in Set.Ico t0 δ, φ t r ∂ν) =
            a0 * φ t0 r + (∫ t in Set.Ioo t0 δ, φ t r ∂ν) := by
          rw [hun, setIntegral_union hdisj measurableSet_Ioo
            (hint_t0δ.mono_set (Set.singleton_subset_iff.mpr (Set.left_mem_Ico.mpr hlt)))
            (hint_t0δ.mono_set Set.Ioo_subset_Ico_self)]
          have hsing : (∫ t in ({t0} : Set ℝ), φ t r ∂ν) = a0 * φ t0 r := by
            rw [← integral_indicator (measurableSet_singleton t0)]
            have hind : ({t0} : Set ℝ).indicator (fun t => φ t r) =
                ({t0} : Set ℝ).indicator (fun _ => φ t0 r) := by
              ext x; by_cases h : x = t0 <;> simp [h]
            rw [hind, integral_indicator (measurableSet_singleton t0), setIntegral_const,
                Measure.real_def, smul_eq_mul]
          rw [hsing]
        have heq_Ioo : (∫ t in Set.Ioo t0 δ, φ t r ∂ν) =
            (ψ r - Cw * Real.exp (-t0 * r)) -
            a0 * (φ t0 r - c t0 * Real.exp (-t0 * r)) - R r := by
          have h1 := hψ_decomp r hr
          rw [hsplit_int r hr, hsplit2] at h1
          linear_combination -h1 - ha0_c * Real.exp (-t0 * r)
        rw [heq_Ioo]
        have h1 := (abs_le.mp (hψ_asymp r hr)).2
        have h2 := (abs_le.mp (hC₁ r hr)).1
        have h3 := (abs_le.mp (hR r hr)).1
        have he1 : Real.exp (-(t0 + 1) * r) ≤ Real.exp (-δ * r) := Real.exp_le_exp.mpr (by nlinarith)
        have he2 : Real.exp (-(t0 + γ) * r) ≤ Real.exp (-δ * r) := Real.exp_le_exp.mpr (by nlinarith)
        have hD_le : D * Real.exp (-(t0 + 1) * r) ≤ D * Real.exp (-δ * r) :=
          mul_le_mul_of_nonneg_left he1 hD
        have hC1_le : a0 * (C₁ * Real.exp (-(t0 + γ) * r)) ≤ a0 * C₁ * Real.exp (-δ * r) := by
          rw [← mul_assoc]
          exact mul_le_mul_of_nonneg_left he2 (mul_nonneg ha0_nn hC₁_nn)
        have hsum : (D + a0 * C₁) * Real.exp (-δ * r) ≤
            (D + a0 * C₁) * (1 + r) ^ ((k : ℝ)⁻¹) * Real.exp (-δ * r) :=
          mul_le_mul_of_nonneg_right (le_mul_of_one_le_right (by positivity) (h1r_ge r hr))
            (le_of_lt (Real.exp_pos _))
        nlinarith
      have hunion : Set.Ioo t0 δ = ⋃ m : ℕ, Set.Ioo t0 (δ - (δ - t0) / ((m : ℝ) + 2)) := by
        ext x
        simp only [Set.mem_Ioo, Set.mem_iUnion]
        constructor
        · intro ⟨ht0x, hxδ⟩
          obtain ⟨m, hm⟩ := exists_nat_gt ((δ - t0) / (δ - x))
          refine ⟨m, ht0x, ?_⟩
          have h1 : (δ - t0) / (δ - x) < (m : ℝ) + 2 := by linarith
          have h2 : δ - t0 < ((m : ℝ) + 2) * (δ - x) := (div_lt_iff₀ (by linarith)).mp h1
          have h3 : (δ - t0) / ((m : ℝ) + 2) < δ - x := (div_lt_iff₀ (by positivity)).mpr (by linarith)
          linarith
        · rintro ⟨m, ht0x, hx⟩
          have : 0 < (δ - t0) / ((m : ℝ) + 2) := div_pos (by linarith) (by positivity)
          exact ⟨ht0x, by linarith⟩
      rw [hunion]
      refine measure_iUnion_null ?_
      intro m
      set s : ℝ := δ - (δ - t0) / ((m : ℝ) + 2)
      have hsδ : s < δ := by
        have : 0 < (δ - t0) / ((m : ℝ) + 2) := div_pos (by linarith) (by positivity)
        linarith
      exact measure_exp_exclusion k hk a δ s δ (D + a0 * C₁ + B) M ha hsδ (by positivity) hM
        φ ν hφ_meas hφ_lb hφ_ub (Set.Ioo t0 δ) (Set.Ioo t0 s) measurableSet_Ioo measurableSet_Ioo
        (fun x hx => ⟨le_of_lt (lt_of_le_of_lt hat hx.1), hx.2⟩)
        (Set.Ioo_subset_Ioo_right (le_of_lt hsδ)) (fun _ ht => le_of_lt ht.2) hupper
    exact ⟨hbelow, hatom, habove⟩

end Rsw084
