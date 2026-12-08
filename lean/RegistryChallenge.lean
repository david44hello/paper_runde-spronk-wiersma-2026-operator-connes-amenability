/-
Copyright (c) 2026 Dave Goel.
Licensed under the Apache License, Version 2.0. See LICENSE and NOTICE.
-/
module

public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.MeasureSpaceDef

/-!
# Standalone Challenge: Measure-Theoretic Tensor-Product Additivity for Exponentially Decaying Kernels

Self-contained Mathlib-only Palomar challenge (pure term-mode, zero tactic proof blocks, zero
custom definitions, zero external hypotheses) declaring Proposition 4.3 (`thm_measure_tensor_additivity`)
of *Runde, Spronk, and Wiersma's (2026) connected-group and tensor-product problems for
Fourier–Stieltjes algebras have negative answers* (`v1.01`). Supporting modules for the remaining
analytical and algebraic engines of the paper live in `Rsw084/` (not selected in `comparator.json`).
-/

@[expose] public section

namespace Rsw084Registry
open MeasureTheory

/-- Proposition 4.3 (`prop:additivity`): Exact measure-theoretic tensor-product additivity modulo
`O((1 + r)^{1/k} e^{-δ r})` for finite Borel measures `ν` on `[a, δ)` integrated against
exponentially decaying kernels `φ(t, r) ~ c(t) e^{-t r}` with error `O(e^{-(t + γ) r})` (`γ > δ`).
When `t₁ + t₂ ≥ δ`, `ν([a, δ)) = 0`; when `a ≤ t₁ + t₂ < δ`, `ν` vanishes on `[a, t₁ + t₂)` and
`(t₁ + t₂, δ)` and concentrates on the single atom `{t₁ + t₂}` with mass `Cw / c(t₁ + t₂)`. -/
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
end Rsw084Registry
