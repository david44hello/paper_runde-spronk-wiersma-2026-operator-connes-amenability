/-
Copyright (c) 2026 Dave Goel.
Licensed under the Apache License, Version 2.0. See LICENSE and NOTICE.
-/
module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.Analysis.MeanInequalities
public import Mathlib.Analysis.Normed.Lp.lpSpace
public import Mathlib.Analysis.Normed.Operator.Basic
public import Mathlib.GroupTheory.QuotientGroup.Basic
public import Mathlib.GroupTheory.Subgroup.Simple
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Ring
public import Mathlib.Topology.Algebra.InfiniteSum.Module
public import Mathlib.Topology.MetricSpace.Sequences
public import Rsw084.Defs.DiscreteCsw

/-!
# Proofs for Theorem 2 (`thm:discrete`): Discrete `C_{σ,w}` Strict Inclusion Engine
-/

@[expose] public section

namespace Rsw084

open scoped BigOperators

/-- Step 2 (Bolzano–Weierstrass diagonal exclusion): no finite-rank bounded tensor sum
`∑_{j<r} u_j(n) v_j(m)` can uniformly approximate `δ_{n,m}` within `< 1/2`. -/
theorem discrete_diagonal_exclusion_proved (r : ℕ) (u v : Fin r → ℕ → ℂ) (M : ℝ)
    (hu : ∀ j n, ‖u j n‖ ≤ M) (hv : ∀ j n, ‖v j n‖ ≤ M) :
    ∀ ε : ℝ, 0 < ε → ε < 1 / 2 →
      ∃ n m : ℕ, ε < ‖(if n = m then (1 : ℂ) else 0) - ∑ j : Fin r, u j n * v j m‖ := by
  intro ε hε hεhalf
  let R : ℝ := max M 0
  let K : Set (Fin r → ℂ × ℂ) :=
    Set.univ.pi fun _ => Metric.closedBall (0 : ℂ) R ×ˢ Metric.closedBall (0 : ℂ) R
  have hK_compact : IsCompact K :=
    isCompact_univ_pi fun _ => (isCompact_closedBall (0 : ℂ) R).prod (isCompact_closedBall (0 : ℂ) R)
  let seq : ℕ → Fin r → ℂ × ℂ := fun n j => (u j n, v j n)
  have hseq_mem : ∀ n, seq n ∈ K := by
    intro n j _
    refine ⟨?_, ?_⟩
    · rw [Metric.mem_closedBall, dist_zero_right]
      exact le_trans (hu j n) (le_max_left M 0)
    · rw [Metric.mem_closedBall, dist_zero_right]
      exact le_trans (hv j n) (le_max_left M 0)
  obtain ⟨L, _, φ, hφ_mono, hφ_lim⟩ := hK_compact.tendsto_subseq hseq_mem
  have hu_lim : ∀ j : Fin r, Filter.Tendsto (fun s => u j (φ s)) Filter.atTop (nhds (L j).1) :=
    fun j =>
      ((continuous_fst.comp (continuous_apply j : Continuous (fun f : Fin r → ℂ × ℂ => f j))).tendsto L).comp hφ_lim
  have hv_lim : ∀ j : Fin r, Filter.Tendsto (fun s => v j (φ s)) Filter.atTop (nhds (L j).2) :=
    fun j =>
      ((continuous_snd.comp (continuous_apply j : Continuous (fun f : Fin r → ℂ × ℂ => f j))).tendsto L).comp hφ_lim
  have hv_lim_shift : ∀ j : Fin r,
      Filter.Tendsto (fun s => v j (φ (s + 1))) Filter.atTop (nhds (L j).2) :=
    fun j => (hv_lim j).comp (Filter.tendsto_add_atTop_nat 1)
  let c : ℂ := ∑ j : Fin r, (L j).1 * (L j).2
  have hdiag_lim : Filter.Tendsto
      (fun s => ∑ j : Fin r, u j (φ s) * v j (φ s)) Filter.atTop (nhds c) :=
    tendsto_finsetSum _ fun j _ => (hu_lim j).mul (hv_lim j)
  have hoff_lim : Filter.Tendsto
      (fun s => ∑ j : Fin r, u j (φ s) * v j (φ (s + 1))) Filter.atTop (nhds c) :=
    tendsto_finsetSum _ fun j _ => (hu_lim j).mul (hv_lim_shift j)
  have hdiff_lim : Filter.Tendsto
      (fun s => (∑ j : Fin r, u j (φ s) * v j (φ s)) -
                (∑ j : Fin r, u j (φ s) * v j (φ (s + 1)))) Filter.atTop (nhds 0) := by
    simpa [sub_self] using hdiag_lim.sub hoff_lim
  have hgap : 0 < 1 - 2 * ε := by linarith
  have hev := (Metric.tendsto_atTop.mp hdiff_lim) (1 - 2 * ε) hgap
  obtain ⟨N, hN⟩ := hev
  have hlt : ‖(∑ j : Fin r, u j (φ N) * v j (φ N)) -
              (∑ j : Fin r, u j (φ N) * v j (φ (N + 1)))‖ < 1 - 2 * ε := by
    simpa [dist_zero_right] using hN N le_rfl
  by_contra hall
  push Not at hall
  have h1 := hall (φ N) (φ N)
  have h2 := hall (φ N) (φ (N + 1))
  have hne : φ N ≠ φ (N + 1) := ne_of_lt (hφ_mono (Nat.lt_succ_self N))
  rw [ite_eq_left rfl] at h1
  rw [ite_eq_right hne] at h2
  set Sdiag : ℂ := ∑ j : Fin r, u j (φ N) * v j (φ N)
  set Soff : ℂ := ∑ j : Fin r, u j (φ N) * v j (φ (N + 1))
  have htri : (1 : ℝ) ≤ ‖1 - Sdiag‖ + ‖Sdiag - Soff‖ + ‖0 - Soff‖ := by
    have heq : (1 : ℂ) = (1 - Sdiag) + (Sdiag - Soff) + -(0 - Soff) := by ring
    calc (1 : ℝ) = ‖(1 : ℂ)‖ := by simp
      _ = ‖(1 - Sdiag) + (Sdiag - Soff) + -(0 - Soff)‖ := by congr 1
      _ ≤ ‖(1 - Sdiag) + (Sdiag - Soff)‖ + ‖-(0 - Soff)‖ := norm_add_le _ _
      _ ≤ ‖1 - Sdiag‖ + ‖Sdiag - Soff‖ + ‖0 - Soff‖ := by
        rw [norm_neg]; exact add_le_add (norm_add_le _ _) le_rfl
  linarith

/-- Step 3a (Goursat's lemma for finite simple quotients): if `G ⧸ N` is finite simple and
`|G ⧸ N| > |G ⧸ K|`, then `G ⧸ (N ⊓ K) ≃* (G ⧸ N) × (G ⧸ K)`. -/
theorem discrete_goursat_simple_quotient_proved {G : Type} [Group G]
    (N K : Subgroup G) [N.Normal] [K.Normal]
    [IsSimpleGroup (G ⧸ N)] [Fintype (G ⧸ N)] [Fintype (G ⧸ K)]
    (hcard : Fintype.card (G ⧸ K) < Fintype.card (G ⧸ N)) :
    Nonempty ((G ⧸ (N ⊓ K)) ≃* (G ⧸ N) × (G ⧸ K)) := by
  let f : G →* (G ⧸ N) × (G ⧸ K) := MonoidHom.prod (QuotientGroup.mk' N) (QuotientGroup.mk' K)
  have hker : f.ker = N ⊓ K := by
    ext g
    simp only [f, MonoidHom.mem_ker, MonoidHom.prod_apply, Prod.mk_eq_one,
      QuotientGroup.mk'_apply, QuotientGroup.eq_one_iff, Subgroup.mem_inf]
  let H : Subgroup (G ⧸ N) := K.map (QuotientGroup.mk' N)
  have : H.Normal := by
    refine ⟨fun x hx g => ?_⟩
    obtain ⟨k, hk, rfl⟩ := hx
    obtain ⟨y, rfl⟩ := QuotientGroup.mk'_surjective N g
    refine ⟨y * k * y⁻¹, Subgroup.Normal.conj_mem ‹K.Normal› k hk y, ?_⟩
    simp [map_mul, map_inv]
  have hHtop : H = ⊤ := by
    rcases IsSimpleGroup.eq_bot_or_eq_top_of_normal H with hbot | htop
    · exfalso
      have hKN : K ≤ N := by
        intro k hk
        have hmem : QuotientGroup.mk' N k ∈ (⊥ : Subgroup (G ⧸ N)) :=
          hbot ▸ ⟨k, hk, rfl⟩
        exact (QuotientGroup.eq_one_iff k).mp (Subgroup.mem_bot.mp hmem)
      let π : (G ⧸ K) →* (G ⧸ N) := QuotientGroup.map K N (MonoidHom.id G) (by simpa using hKN)
      have hπ_surj : Function.Surjective π := by
        intro q
        obtain ⟨g, rfl⟩ := QuotientGroup.mk'_surjective N q
        exact ⟨QuotientGroup.mk' K g, rfl⟩
      have hle := Fintype.card_le_of_surjective π hπ_surj
      omega
    · exact htop
  have hsurj : Function.Surjective f := by
    rintro ⟨a, b⟩
    obtain ⟨x, rfl⟩ := QuotientGroup.mk'_surjective N a
    obtain ⟨y, rfl⟩ := QuotientGroup.mk'_surjective K b
    have hmem : QuotientGroup.mk' N (y⁻¹ * x) ∈ H := by rw [hHtop]; trivial
    obtain ⟨k, hk, hkeq⟩ := hmem
    refine ⟨y * k, ?_⟩
    apply Prod.ext
    · change QuotientGroup.mk' N (y * k) = QuotientGroup.mk' N x
      rw [map_mul, hkeq, ← map_mul, mul_inv_cancel_left]
    · change QuotientGroup.mk' K (y * k) = QuotientGroup.mk' K y
      simp only [map_mul, QuotientGroup.mk'_apply, (QuotientGroup.eq_one_iff k).mpr hk, mul_one]
  exact ⟨(QuotientGroup.quotientMulEquivOfEq hker.symm).trans
    (QuotientGroup.quotientKerEquivOfSurjective f hsurj)⟩

/-- Step 3b (Exact Schur-orthogonality isometric embedding and `1/k` decay):
`V = schurEmbed k` is isometric, `‖V*(ξ ⊗ α)‖ ≤ k^{-1/2}`, and
`‖⟨V*(ξ ⊗ α), V*(ζ ⊗ β)⟩‖ ≤ k⁻¹` for unit vectors `ξ, ζ ∈ ℂ^k` and `α, β ∈ H^k`. -/
theorem discrete_schur_decay_proved {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (k : ℕ) (hk : 0 < k) :
    (∀ f : H, tensorNormSq (schurEmbed k f) = ‖f‖ ^ 2) ∧
    (∀ (ξ : Fin k → ℂ) (α : Fin k → H),
      (∑ i : Fin k, ‖ξ i‖ ^ 2 = 1) → (∑ i : Fin k, ‖α i‖ ^ 2 = 1) →
      (∀ f : H, @inner ℂ H _ f (schurAdjoint k ξ α) = tensorInner (schurEmbed k f) (pureTensor ξ α)) ∧
      ‖schurAdjoint k ξ α‖ ≤ (Real.sqrt (k : ℝ))⁻¹) ∧
    (∀ (ξ ζ : Fin k → ℂ) (α β : Fin k → H),
      (∑ i : Fin k, ‖ξ i‖ ^ 2 = 1) → (∑ i : Fin k, ‖α i‖ ^ 2 = 1) →
      (∑ i : Fin k, ‖ζ i‖ ^ 2 = 1) → (∑ i : Fin k, ‖β i‖ ^ 2 = 1) →
      ‖@inner ℂ H _ (schurAdjoint k ξ α) (schurAdjoint k ζ β)‖ ≤ ((k : ℝ))⁻¹) := by
  have hkR : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk
  have hsqrt_nn : 0 ≤ Real.sqrt (k : ℝ) := Real.sqrt_nonneg _
  have hisom : ∀ f : H, tensorNormSq (schurEmbed k f) = ‖f‖ ^ 2 := by
    intro f
    unfold tensorNormSq schurEmbed
    have hinner : ∀ i : Fin k,
        ∑ j : Fin k, ‖if i = j then (((Real.sqrt (k : ℝ))⁻¹ : ℝ) : ℂ) • f else 0‖ ^ 2 =
          (k : ℝ)⁻¹ * ‖f‖ ^ 2 := by
      intro i
      rw [Finset.sum_eq_single i]
      · simp only [↓reduceIte, norm_smul, Complex.norm_real,
          Real.norm_of_nonneg (inv_nonneg.mpr hsqrt_nn), mul_pow, inv_pow,
          Real.sq_sqrt (le_of_lt hkR)]
      · intro j _ hji; simp [Ne.symm hji]
      · intro h; exact absurd (Finset.mem_univ i) h
    simp_rw [hinner, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    rw [← mul_assoc, mul_inv_cancel₀ (ne_of_gt hkR), one_mul]
  have hadj_and_bound : ∀ (ξ : Fin k → ℂ) (α : Fin k → H),
      (∑ i : Fin k, ‖ξ i‖ ^ 2 = 1) → (∑ i : Fin k, ‖α i‖ ^ 2 = 1) →
      (∀ f : H, @inner ℂ H _ f (schurAdjoint k ξ α) = tensorInner (schurEmbed k f) (pureTensor ξ α)) ∧
      ‖schurAdjoint k ξ α‖ ≤ (Real.sqrt (k : ℝ))⁻¹ := by
    intro ξ α hξ hα
    constructor
    · intro f
      unfold schurAdjoint tensorInner schurEmbed pureTensor
      rw [inner_smul_right, inner_sum, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i _
      rw [Finset.sum_eq_single i]
      · simp only [↓reduceIte, inner_smul_left, Complex.conj_ofReal]
      · intro j _ hji; simp [Ne.symm hji]
      · intro h; exact absurd (Finset.mem_univ i) h
    · unfold schurAdjoint
      rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.mpr hsqrt_nn)]
      have hsum_le : ‖∑ i : Fin k, ξ i • α i‖ ≤ 1 := by
        calc ‖∑ i : Fin k, ξ i • α i‖
            ≤ ∑ i : Fin k, ‖ξ i • α i‖ := norm_sum_le _ _
          _ = ∑ i : Fin k, ‖ξ i‖ * ‖α i‖ := Finset.sum_congr rfl fun i _ => norm_smul _ _
          _ ≤ Real.sqrt (∑ i : Fin k, ‖ξ i‖ ^ 2) * Real.sqrt (∑ i : Fin k, ‖α i‖ ^ 2) :=
              Real.sum_mul_le_sqrt_mul_sqrt _ _ _
          _ = 1 := by rw [hξ, hα, Real.sqrt_one, mul_one]
      calc (Real.sqrt (k : ℝ))⁻¹ * ‖∑ i : Fin k, ξ i • α i‖
          ≤ (Real.sqrt (k : ℝ))⁻¹ * 1 :=
            mul_le_mul_of_nonneg_left hsum_le (inv_nonneg.mpr hsqrt_nn)
        _ = (Real.sqrt (k : ℝ))⁻¹ := mul_one _
  refine ⟨hisom, hadj_and_bound, fun ξ ζ α β hξ hα hζ hβ => ?_⟩
  have h1 := (hadj_and_bound ξ α hξ hα).2
  have h2 := (hadj_and_bound ζ β hζ hβ).2
  calc ‖@inner ℂ H _ (schurAdjoint k ξ α) (schurAdjoint k ζ β)‖
      ≤ ‖schurAdjoint k ξ α‖ * ‖schurAdjoint k ζ β‖ := norm_inner_le_norm _ _
    _ ≤ (Real.sqrt (k : ℝ))⁻¹ * (Real.sqrt (k : ℝ))⁻¹ :=
        mul_le_mul h1 h2 (norm_nonneg _) (inv_nonneg.mpr hsqrt_nn)
    _ = ((k : ℝ))⁻¹ := by rw [← mul_inv, Real.mul_self_sqrt (le_of_lt hkR)]

/-- Step 4a (Orthogonal central-projection `ℓ¹`-summability): for any `φ ∈ X*` and orthogonal
block-bounded family `E`, `∑_n ‖φ ∘ E_n‖ ≤ ‖φ‖`. -/
theorem discrete_orth_l1_summable_proved {X : Type} [NormedAddCommGroup X] [NormedSpace ℂ X]
    (E : ℕ → X →L[ℂ] X) (hE : HasOrthogonalBlockBound X E) (φ : StrongDual ℂ X) :
    Summable (fun n => ‖φ.comp (E n)‖) ∧ (∑' n, ‖φ.comp (E n)‖) ≤ ‖φ‖ := by
  have hpartial : ∀ N : ℕ, ∑ n ∈ Finset.range N, ‖φ.comp (E n)‖ ≤ ‖φ‖ := by
    intro N
    apply le_of_forall_pos_le_add
    intro ε hε
    have hstep : ∀ i : Fin N, ∃ x : X, ‖x‖ ≤ 1 ∧
        ‖φ.comp (E i.val)‖ - ε / ((N : ℝ) + 1) ≤ ‖φ (E i.val x)‖ := by
      intro i
      by_cases h0 : ‖φ.comp (E i.val)‖ = 0
      · refine ⟨0, by simp, ?_⟩
        rw [h0, map_zero, map_zero, norm_zero]
        have hpos : 0 < ε / ((N : ℝ) + 1) := div_pos hε (by positivity)
        linarith
      · have hpos : 0 < ‖φ.comp (E i.val)‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm h0)
        let r : ℝ := max 0 (‖φ.comp (E i.val)‖ - ε / ((N : ℝ) + 1))
        have hr_lt : r < ‖φ.comp (E i.val)‖ := by
          have hdiv : 0 < ε / ((N : ℝ) + 1) := div_pos hε (by positivity)
          exact max_lt hpos (by linarith)
        have hnot : ¬ ∀ y : X, ‖(φ.comp (E i.val)) y‖ ≤ r * ‖y‖ := fun hall =>
          not_le_of_gt hr_lt (ContinuousLinearMap.opNorm_le_bound _ (le_max_left 0 _) hall)
        push Not at hnot
        obtain ⟨y, hy⟩ := hnot
        have hy_ne : ‖y‖ ≠ 0 := by
          intro hy0
          have hyz : y = 0 := norm_eq_zero.mp hy0
          subst hyz
          simp at hy
        have hy_pos : 0 < ‖y‖ := lt_of_le_of_ne (norm_nonneg y) (Ne.symm hy_ne)
        let x : X := ((‖y‖⁻¹ : ℝ) : ℂ) • y
        have hx_norm : ‖x‖ ≤ 1 := by
          simp only [x, norm_smul, Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.mpr (le_of_lt hy_pos))]
          rw [inv_mul_cancel₀ hy_ne]
        refine ⟨x, hx_norm, ?_⟩
        have hval : ‖φ (E i.val x)‖ = ‖y‖⁻¹ * ‖(φ.comp (E i.val)) y‖ := by
          change ‖(φ.comp (E i.val)) (((‖y‖⁻¹ : ℝ) : ℂ) • y)‖ = _
          rw [map_smul, norm_smul, Complex.norm_real,
            Real.norm_of_nonneg (inv_nonneg.mpr (le_of_lt hy_pos))]
        rw [hval]
        have hlt : r < ‖y‖⁻¹ * ‖(φ.comp (E i.val)) y‖ := by
          rw [inv_mul_eq_div, lt_div_iff₀ hy_pos]
          exact hy
        exact le_trans (le_max_right 0 _) (le_of_lt hlt)
    choose x hx_norm hx_val using hstep
    let c : Fin N → ℂ := fun i =>
      if φ (E i.val (x i)) = 0 then 1 else ((‖φ (E i.val (x i))‖ : ℝ) : ℂ) / φ (E i.val (x i))
    have hc_norm : ∀ i : Fin N, ‖c i‖ = 1 := by
      intro i
      dsimp only [c]
      split_ifs with h0
      · simp
      · rw [norm_div, Complex.norm_real, Real.norm_of_nonneg (norm_nonneg _),
          div_self (norm_ne_zero_iff.mpr h0)]
    have hc_val : ∀ i : Fin N, φ (E i.val (c i • x i)) = ((‖φ (E i.val (x i))‖ : ℝ) : ℂ) := by
      intro i
      rw [map_smul, map_smul, smul_eq_mul]
      dsimp only [c]
      split_ifs with h0
      · simp [h0]
      · exact div_mul_cancel₀ _ h0
    have hcx_norm : ∀ i : Fin N, ‖c i • x i‖ ≤ 1 := fun i => by
      rw [norm_smul, hc_norm i, one_mul]; exact hx_norm i
    have hsum_norm : ‖∑ i : Fin N, E i.val (c i • x i)‖ ≤ 1 := hE N (fun i => c i • x i) hcx_norm
    have hsum_le : ∑ i : Fin N, ‖φ (E i.val (x i))‖ ≤ ‖φ‖ := by
      have heq : φ (∑ i : Fin N, E i.val (c i • x i)) =
          ((∑ i : Fin N, ‖φ (E i.val (x i))‖ : ℝ) : ℂ) := by
        rw [map_sum, Complex.ofReal_sum]
        exact Finset.sum_congr rfl fun i _ => hc_val i
      have hnn : 0 ≤ ∑ i : Fin N, ‖φ (E i.val (x i))‖ :=
        Finset.sum_nonneg fun i _ => norm_nonneg _
      calc ∑ i : Fin N, ‖φ (E i.val (x i))‖
          = ‖((∑ i : Fin N, ‖φ (E i.val (x i))‖ : ℝ) : ℂ)‖ := by
            rw [Complex.norm_real, Real.norm_of_nonneg hnn]
        _ = ‖φ (∑ i : Fin N, E i.val (c i • x i))‖ := by rw [← heq]
        _ ≤ ‖φ‖ * ‖∑ i : Fin N, E i.val (c i • x i)‖ := φ.le_opNorm _
        _ ≤ ‖φ‖ * 1 := mul_le_mul_of_nonneg_left hsum_norm (norm_nonneg φ)
        _ = ‖φ‖ := mul_one _
    have hfin : ∑ n ∈ Finset.range N, ‖φ.comp (E n)‖ = ∑ i : Fin N, ‖φ.comp (E i.val)‖ :=
      (Fin.sum_univ_eq_sum_range (fun n => ‖φ.comp (E n)‖) N).symm
    rw [hfin]
    have hsub : ∑ i : Fin N, (‖φ.comp (E i.val)‖ - ε / ((N : ℝ) + 1)) ≤
        ∑ i : Fin N, ‖φ (E i.val (x i))‖ :=
      Finset.sum_le_sum fun i _ => hx_val i
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul] at hsub
    have hfrac : (N : ℝ) * (ε / ((N : ℝ) + 1)) ≤ ε := by
      rw [mul_div_assoc', div_le_iff₀ (by positivity : (0 : ℝ) < (N : ℝ) + 1)]
      nlinarith
    linarith
  have hsumm : Summable (fun n => ‖φ.comp (E n)‖) :=
    summable_of_sum_range_le (fun _ => norm_nonneg _) hpartial
  exact ⟨hsumm, hsumm.tsum_le_of_sum_range_le hpartial⟩

/-- Step 4b (`c_0`-vanishing under finite-multiplicity `1/k_σ` decay). -/
theorem discrete_c0_decay_proved {SigmaFd : Type} (dimFd : SigmaFd → ℕ) (ρ : SigmaFd → ℝ) (C : ℝ)
    (hpos : ∀ σ, 0 < dimFd σ)
    (hfin : ∀ K : ℕ, Set.Finite {σ : SigmaFd | dimFd σ ≤ K})
    (hnn : ∀ σ, 0 ≤ ρ σ)
    (hbd : ∀ σ, ρ σ ≤ C / (dimFd σ : ℝ)) :
    Filter.Tendsto ρ Filter.cofinite (nhds 0) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  let K : ℕ := Nat.ceil (max 0 C / ε)
  rw [Filter.Eventually, Filter.mem_cofinite]
  apply (hfin K).subset
  intro σ hσ
  change ¬ dist (ρ σ) 0 < ε at hσ
  change dimFd σ ≤ K
  by_contra hlt
  push Not at hlt
  apply hσ
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (hnn σ)]
  have hKlt : max 0 C / ε < (dimFd σ : ℝ) :=
    lt_of_le_of_lt (Nat.le_ceil _) (Nat.cast_lt.mpr hlt)
  have hdim_pos : (0 : ℝ) < (dimFd σ : ℝ) := Nat.cast_pos.mpr (hpos σ)
  calc ρ σ ≤ C / (dimFd σ : ℝ) := hbd σ
    _ ≤ max 0 C / (dimFd σ : ℝ) := div_le_div_of_nonneg_right (le_max_right 0 C) (le_of_lt hdim_pos)
    _ < ε := by
      rw [div_lt_iff₀ hdim_pos]
      have h1 := (div_lt_iff₀ hε).mp hKlt
      linarith

/-- Full Theorem 2 assembly on any `DiscreteCswSystem`. -/
theorem discrete_csw_system_separation_proved (S : DiscreteCswSystem) :
    S.aInCsw ∧ ¬ S.aInMinTensor := by
  constructor
  · intro φ
    dsimp only
    obtain ⟨hsumm, hle⟩ := discrete_orth_l1_summable_proved S.E S.E_orth φ
    refine ⟨hsumm, hle, fun n => S.headTerm_holds φ n, ?_⟩
    have hsumm_dual : Summable (fun n => φ.comp (S.E n)) := hsumm.of_norm
    let φhead : StrongDual ℂ S.X := ∑' n, φ.comp (S.E n)
    let φtail : StrongDual ℂ S.X := φ - φhead
    have htail_zero : ∀ m x, φtail (S.E m x) = 0 := by
      intro m x
      have heval : φhead (S.E m x) = ∑' n, (φ.comp (S.E n)) (S.E m x) :=
        ((ContinuousLinearMap.apply ℂ ℂ (S.E m x)).hasSum hsumm_dual.hasSum).tsum_eq.symm
      have hterm : ∀ n, (φ.comp (S.E n)) (S.E m x) = if n = m then φ (S.E m x) else 0 := by
        intro n
        change φ (S.E n (S.E m x)) = _
        rw [S.E_idem n m x]
        split_ifs with hnm
        · subst hnm; rfl
        · exact map_zero φ
      have hhead_eq : φhead (S.E m x) = φ (S.E m x) := by
        rw [heval]
        simp_rw [hterm]
        exact tsum_ite_eq m (fun _ => φ (S.E m x))
      change φ (S.E m x) - φhead (S.E m x) = 0
      rw [hhead_eq, sub_self]
    refine ⟨φtail, htail_zero, ?_⟩
    exact discrete_c0_decay_proved S.dimFd (S.blockNorm φtail) ‖φtail‖
      S.dimFd_pos S.finite_below (S.blockNorm_nonneg φtail) (S.tail_schur_bound φtail htail_zero)
  · intro hmin
    obtain ⟨b, hb_alg, hb_dist⟩ := hmin (1 / 4) (by norm_num)
    obtain ⟨r, u, v, M, hu, hv, heval⟩ := S.algTensor_eval b hb_alg
    obtain ⟨n, m, hgt⟩ := discrete_diagonal_exclusion_proved r u v M hu hv (1 / 4)
      (by norm_num) (by norm_num)
    have hle : ‖(if n = m then (1 : ℂ) else 0) - ∑ j : Fin r, u j n * v j m‖ ≤ ‖S.a - b‖ := by
      rw [← S.tauPair_a n m, ← heval n m, ← map_sub]
      calc ‖S.tauPair n m (S.a - b)‖
          ≤ ‖S.tauPair n m‖ * ‖S.a - b‖ := (S.tauPair n m).le_opNorm _
        _ ≤ 1 * ‖S.a - b‖ := mul_le_mul_of_nonneg_right (S.tauPair_norm n m) (norm_nonneg _)
        _ = ‖S.a - b‖ := one_mul _
    linarith

/-- Non-vacuity witness for `DiscreteCswSystem` realized concretely on `ℓ^∞(ℕ × ℕ, ℂ)`. -/
theorem discreteCswSystem_nonempty_proved : Nonempty DiscreteCswSystem := by
  let X := lp (fun _ : ℕ × ℕ => ℂ) ⊤
  let E_fun : ℕ → X → X := fun n f =>
    ⟨fun p => if p.2 = n then f p else 0, by
      show Memℓp (fun p : ℕ × ℕ => if p.2 = n then f p else 0) ⊤
      rw [memℓp_infty_iff]
      refine ⟨‖f‖, ?_⟩
      rintro _ ⟨p, rfl⟩
      dsimp only
      split_ifs
      · exact lp.norm_apply_le_norm (by simp) f p
      · rw [norm_zero]; exact norm_nonneg f⟩
  let E : ℕ → X →L[ℂ] X := fun n =>
    LinearMap.mkContinuous
      { toFun := E_fun n
        map_add' := fun f g => by
          ext p; change (if p.2 = n then f p + g p else 0) =
            (if p.2 = n then f p else 0) + (if p.2 = n then g p else 0)
          split_ifs <;> simp
        map_smul' := fun c f => by
          ext p; change (if p.2 = n then c * f p else 0) = c * (if p.2 = n then f p else 0)
          split_ifs <;> simp }
      1
      (fun f => by
        rw [one_mul]
        refine lp.norm_le_of_forall_le (norm_nonneg f) fun p => ?_
        change ‖if p.2 = n then f p else 0‖ ≤ ‖f‖
        split_ifs
        · exact lp.norm_apply_le_norm (by simp) f p
        · rw [norm_zero]; exact norm_nonneg f)
  have hE_orth : HasOrthogonalBlockBound X E := by
    intro N x hx
    refine lp.norm_le_of_forall_le zero_le_one fun p => ?_
    have hval : (∑ i : Fin N, E i.val (x i)) p =
        ∑ i : Fin N, if p.2 = i.val then x i p else 0 := by
      have hsum : ∀ (s : Finset (Fin N)) (g : Fin N → X), (∑ i ∈ s, g i) p = ∑ i ∈ s, g i p := by
        intro s g; classical
        induction s using Finset.induction with
        | empty => simp
        | insert a s ha ih =>
          rw [Finset.sum_insert ha, lp.coeFn_add, Pi.add_apply, ih, Finset.sum_insert ha]
      exact hsum Finset.univ (fun i => E i.val (x i))
    rw [hval]
    by_cases hlt : p.2 < N
    · let i0 : Fin N := ⟨p.2, hlt⟩
      rw [Finset.sum_eq_single i0]
      · simp only [i0, ↓reduceIte]
        exact le_trans (lp.norm_apply_le_norm (by simp) (x i0) p) (hx i0)
      · intro i _ hne
        have hne' : p.2 ≠ i.val := fun h => hne (Fin.ext h.symm)
        simp [hne']
      · intro h; exact absurd (Finset.mem_univ i0) h
    · have h0 : (∑ i : Fin N, if p.2 = i.val then x i p else 0) = 0 := by
        apply Finset.sum_eq_zero; intro i _
        have hne : p.2 ≠ i.val := by omega
        simp [hne]
      rw [h0, norm_zero]
      exact zero_le_one
  let a : X :=
    ⟨fun p => if p.1 = p.2 then 1 else 0, by
      show Memℓp (fun p : ℕ × ℕ => if p.1 = p.2 then (1 : ℂ) else 0) ⊤
      rw [memℓp_infty_iff]
      refine ⟨1, ?_⟩
      rintro _ ⟨p, rfl⟩
      dsimp only
      split_ifs <;> simp⟩
  let tauPair : ℕ → ℕ → X →L[ℂ] ℂ := fun n m =>
    LinearMap.mkContinuous
      { toFun := fun f => f (n, m)
        map_add' := fun f g => rfl
        map_smul' := fun c f => rfl }
      1
      (fun f => by rw [one_mul]; exact lp.norm_apply_le_norm (by simp) f (n, m))
  refine ⟨{
    X := X
    SigmaFd := ℕ
    dimFd := fun n => n + 1
    dimFd_pos := fun n => Nat.succ_pos n
    finite_below := fun K => (Set.finite_Iic K).subset fun n hn => by
      change n + 1 ≤ K at hn; exact Nat.le_of_succ_le hn
    E := E
    E_orth := hE_orth
    E_idem := fun m n f => by
      ext p
      change (if p.2 = m then (if p.2 = n then f p else 0) else 0) =
        (if m = n then E m f else 0) p
      by_cases hmn : m = n
      · subst hmn
        simp only [↓reduceIte, E, E_fun, LinearMap.mkContinuous_apply, LinearMap.coe_mk, AddHom.coe_mk]
        split_ifs <;> rfl
      · simp only [hmn, ↓reduceIte, lp.coeFn_zero, Pi.zero_apply]
        split_ifs with h1 h2
        · exact absurd (h1.symm.trans h2) hmn
        · rfl
        · rfl
    a := a
    tauPair := tauPair
    tauPair_norm := fun n m => ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun f => by
      rw [one_mul]; exact lp.norm_apply_le_norm (by simp) f (n, m)
    tauPair_a := fun n m => rfl
    isAlgTensor := fun b =>
      ∃ (r : ℕ) (u v : Fin r → ℕ → ℂ) (M : ℝ),
        (∀ j n, ‖u j n‖ ≤ M) ∧ (∀ j n, ‖v j n‖ ≤ M) ∧
        ∀ n m, tauPair n m b = ∑ j : Fin r, u j n * v j m
    algTensor_eval := fun _ h => h
    blockNorm := fun _ _ => 0
    blockNorm_nonneg := fun _ _ => le_rfl
    headTermInCStar := fun _ _ => True
    headTerm_holds := fun _ _ => trivial
    tail_schur_bound := fun φ _ σ => div_nonneg (norm_nonneg φ) (Nat.cast_nonneg _)
  }⟩

end Rsw084
