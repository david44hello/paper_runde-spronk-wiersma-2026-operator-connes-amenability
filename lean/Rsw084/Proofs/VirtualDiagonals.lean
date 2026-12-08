/-
Copyright (c) 2026 Dave Goel.
Licensed under the Apache License, Version 2.0. See LICENSE and NOTICE.
-/
module

public import Mathlib.Analysis.Normed.Group.Quotient
public import Mathlib.Analysis.Normed.Operator.Basic
public import Mathlib.MeasureTheory.Measure.MeasureSpaceDef
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring
public import Rsw084.Defs.VirtualDiagonals

/-!
# Proofs for Theorem 3 (`thm:vdiag`): Fubini Predual, Operator Johnson Criterion, & Norm-1 Diagonals
-/

@[expose] public section

namespace Rsw084

open MeasureTheory

/-- Theorem 3(1) (Fubini predual identification): a bounded bilinear form `Φ` on `B = StrongDual ℂ C`
is separately weak*-continuous iff its left and right slice maps land in the canonical image of `C`
inside `B* = C**`. -/
theorem thm_3_1_fubini_predual_proved {C : Type} [NormedAddCommGroup C] [NormedSpace ℂ C]
    (Φ : StrongDual ℂ C →L[ℂ] StrongDual ℂ C →L[ℂ] ℂ) :
    IsSeparatelyWeakStarCont Φ ↔ InFubiniProduct Φ := by
  unfold IsSeparatelyWeakStarCont InFubiniProduct
  constructor
  · rintro ⟨hL, hR⟩
    refine ⟨fun u => ?_, fun v => ?_⟩
    · obtain ⟨x, hx⟩ := hL u
      refine ⟨x, ?_⟩
      ext v
      exact (hx v).symm
    · obtain ⟨y, hy⟩ := hR v
      refine ⟨y, ?_⟩
      ext u
      exact (hy u).symm
  · rintro ⟨hL, hR⟩
    refine ⟨fun u => ?_, fun v => ?_⟩
    · obtain ⟨x, hx⟩ := hL u
      refine ⟨x, fun v => ?_⟩
      have := congrArg (fun f : StrongDual ℂ (StrongDual ℂ C) => f v) hx
      exact this.symm
    · obtain ⟨y, hy⟩ := hR v
      refine ⟨y, fun u => ?_⟩
      have := congrArg (fun f : StrongDual ℂ (StrongDual ℂ C) => f u) hy
      exact this.symm

/-! ### Helper linearity lemmas for `DualBanachAlg` and `DualUnitalBimodule` -/

private lemma dba_pair_sub_right (D : DualBanachAlg) (a : D.A) (ψ₁ ψ₂ : D.Pre) :
    D.pair a (ψ₁ - ψ₂) = D.pair a ψ₁ - D.pair a ψ₂ := by
  have heq : ψ₁ - ψ₂ = (-1 : ℂ) • ψ₂ + ψ₁ := by rw [neg_one_smul, add_comm, sub_eq_add_neg]
  rw [heq, D.pair_linear_right]
  ring

private lemma dba_pair_eq_of_forall (D : DualBanachAlg) {a b : D.A}
    (h : ∀ ψ : D.Pre, D.pair a ψ = D.pair b ψ) : a = b := by
  apply sub_eq_zero.mp
  apply D.pair_sep_A
  intro ψ
  have h1 := D.pair_linear_left 1 (a - b) b ψ
  rw [one_smul, sub_add_cancel, one_mul] at h1
  rw [h ψ] at h1
  linear_combination -h1

private lemma dba_mStar_actL (D : DualBanachAlg) (a : D.A) (ψ : D.Pre) :
    ∃ ψ' : D.Pre, D.actL a (D.mStar ψ) = D.mStar ψ' ∧ ∀ x : D.A, D.pair (x * a) ψ = D.pair x ψ' := by
  obtain ⟨ψ', hψ'⟩ := D.mul_weakStar_left a ψ
  refine ⟨ψ', D.evalBilin_ext _ _ fun x y => ?_, hψ'⟩
  rw [D.eval_actL, D.eval_mStar, D.eval_mStar, ← mul_assoc, hψ']

private lemma dba_mStar_actR (D : DualBanachAlg) (a : D.A) (ψ : D.Pre) :
    ∃ ψ' : D.Pre, D.actR a (D.mStar ψ) = D.mStar ψ' ∧ ∀ y : D.A, D.pair (a * y) ψ = D.pair y ψ' := by
  obtain ⟨ψ', hψ'⟩ := D.mul_weakStar_right a ψ
  refine ⟨ψ', D.evalBilin_ext _ _ fun x y => ?_, hψ'⟩
  rw [D.eval_actR, D.eval_mStar, D.eval_mStar, mul_assoc, hψ']

private lemma bimod_epair_add_right {D : DualBanachAlg} {e : D.A} (E : DualUnitalBimodule D e)
    (φ : E.EPre) (x y : E.E) : E.epair φ (x + y) = E.epair φ x + E.epair φ y := by
  have h := E.epair_linear_right 1 φ x y
  simpa using h

private lemma bimod_epair_sub_right {D : DualBanachAlg} {e : D.A} (E : DualUnitalBimodule D e)
    (φ : E.EPre) (x y : E.E) : E.epair φ (x - y) = E.epair φ x - E.epair φ y := by
  have heq : x - y = (-1 : ℂ) • y + x := by rw [neg_one_smul, add_comm, sub_eq_add_neg]
  rw [heq, E.epair_linear_right]
  ring

private lemma bimod_epair_eq_of_forall {D : DualBanachAlg} {e : D.A} (E : DualUnitalBimodule D e)
    {x y : E.E} (h : ∀ φ : E.EPre, E.epair φ x = E.epair φ y) : x = y := by
  apply sub_eq_zero.mp
  apply E.epair_sep_E
  intro φ
  rw [bimod_epair_sub_right, h φ, sub_self]

/-- Theorem 3(2) (Bidirectional Operator Johnson Criterion):
A dual Banach algebra `D` admits a normal virtual diagonal `M ∈ CB2σ*` if and only if `D` is
unital (admits a two-sided unit `e ∈ D.A`) and every weak*-continuous, bounded derivation
`Der : D.A → E` into any dual, unital `D.A`-bimodule `E` is inner. -/
theorem thm_3_2_operator_johnson_criterion_proved (D : DualBanachAlg) :
    (∃ M : StrongDual ℂ D.CB2σ, D.IsNormalVirtualDiagonal M) ↔
    (∃ e : D.A, (∀ a : D.A, e * a = a ∧ a * e = a) ∧
      ∀ (E : DualUnitalBimodule D e) (Der : WeakStarBoundedDeriv D e E), Der.IsInner) := by
  constructor
  · -- Forward direction `(→)`
    rintro ⟨M, hM_comm, hM_unit⟩
    let e : D.A := D.Δσ M
    have he : ∀ a : D.A, e * a = a ∧ a * e = a := by
      intro a
      refine ⟨?_, hM_unit a⟩
      apply dba_pair_eq_of_forall D
      intro ψ
      obtain ⟨ψ₁, hm1, hp1⟩ := dba_mStar_actL D a ψ
      obtain ⟨ψ₂, hm2, hp2⟩ := dba_mStar_actR D a ψ
      have hcomm := congrArg (fun f : StrongDual ℂ D.CB2σ => f (D.mStar ψ)) (hM_comm a)
      change M (D.actR a (D.mStar ψ)) = M (D.actL a (D.mStar ψ)) at hcomm
      calc D.pair (e * a) ψ = D.pair e ψ₁ := hp1 e
        _ = M (D.mStar ψ₁) := D.pair_Δσ M ψ₁
        _ = M (D.actL a (D.mStar ψ)) := by rw [← hm1]
        _ = M (D.actR a (D.mStar ψ)) := hcomm.symm
        _ = M (D.mStar ψ₂) := by rw [hm2]
        _ = D.pair e ψ₂ := (D.pair_Δσ M ψ₂).symm
        _ = D.pair (a * e) ψ := (hp2 e).symm
        _ = D.pair a ψ := by rw [hM_unit a]
    refine ⟨e, he, fun E Der => ?_⟩
    obtain ⟨C_L, hCL_nn, hCL⟩ := E.lmul_bound
    obtain ⟨C_D, hCD_nn, hCD⟩ := Der.bound
    have hws_left : ∀ (φ : E.EPre) (b : D.A),
        ∃ ψ : D.Pre, ∀ a : D.A, E.epair φ (E.lmul a (Der.toFun b)) = D.pair a ψ := by
      intro φ b
      obtain ⟨ψ₁, hψ₁⟩ := Der.weakStarCont φ
      obtain ⟨ψ₂, hψ₂⟩ := D.mul_weakStar_left b ψ₁
      obtain ⟨ψ₃, hψ₃⟩ := Der.weakStarCont (E.preL b φ)
      refine ⟨ψ₂ - ψ₃, fun a => ?_⟩
      have hd : E.lmul a (Der.toFun b) = Der.toFun (a * b) - E.rmul (Der.toFun a) b :=
        eq_sub_of_add_eq (Der.deriv a b).symm
      rw [hd, bimod_epair_sub_right, hψ₁ (a * b), hψ₂ a, E.epair_rmul, hψ₃ a, dba_pair_sub_right]
    have hws_right : ∀ (φ : E.EPre) (a : D.A),
        ∃ ψ : D.Pre, ∀ b : D.A, E.epair φ (E.lmul a (Der.toFun b)) = D.pair b ψ := by
      intro φ a
      obtain ⟨ψ, hψ⟩ := Der.weakStarCont (E.preR φ a)
      exact ⟨ψ, fun b => by rw [E.epair_lmul, hψ b]⟩
    have hθ_ex : ∀ φ : E.EPre,
        ∃ Φ : D.CB2σ, (∀ a b : D.A, D.evalBilin Φ a b = E.epair φ (E.lmul a (Der.toFun b))) ∧
          ‖Φ‖ ≤ (C_L * C_D) * ‖φ‖ := by
      intro φ
      refine D.mkForm (fun a b => E.epair φ (E.lmul a (Der.toFun b))) ((C_L * C_D) * ‖φ‖)
        (by positivity) (fun a b => ?_) (hws_left φ) (hws_right φ)
      calc ‖E.epair φ (E.lmul a (Der.toFun b))‖
          ≤ C_L * ‖φ‖ * ‖a‖ * ‖Der.toFun b‖ := hCL φ a (Der.toFun b)
        _ ≤ C_L * ‖φ‖ * ‖a‖ * (C_D * ‖b‖) := by
            apply mul_le_mul_of_nonneg_left (hCD b) (by positivity)
        _ = C_L * C_D * ‖φ‖ * ‖a‖ * ‖b‖ := by ring
    choose θ hθ_eval hθ_norm using hθ_ex
    have hθ_lin : ∀ (c : ℂ) (φ₁ φ₂ : E.EPre), θ (c • φ₁ + φ₂) = c • θ φ₁ + θ φ₂ := by
      intro c φ₁ φ₂
      apply D.evalBilin_ext
      intro a b
      rw [hθ_eval, E.epair_linear_left, D.evalBilin_linear, hθ_eval, hθ_eval]
    let F : E.EPre → ℂ := fun φ => M (θ φ)
    have hF_lin : ∀ (c : ℂ) (φ₁ φ₂ : E.EPre), F (c • φ₁ + φ₂) = c * F φ₁ + F φ₂ := by
      intro c φ₁ φ₂
      change M (θ (c • φ₁ + φ₂)) = c * M (θ φ₁) + M (θ φ₂)
      rw [hθ_lin, map_add, map_smul, smul_eq_mul]
    have hF_bd : ∃ C : ℝ, ∀ φ : E.EPre, ‖F φ‖ ≤ C * ‖φ‖ := by
      refine ⟨‖M‖ * (C_L * C_D), fun φ => ?_⟩
      calc ‖M (θ φ)‖ ≤ ‖M‖ * ‖θ φ‖ := M.le_opNorm _
        _ ≤ ‖M‖ * ((C_L * C_D) * ‖φ‖) := mul_le_mul_of_nonneg_left (hθ_norm φ) (norm_nonneg M)
        _ = ‖M‖ * (C_L * C_D) * ‖φ‖ := by ring
    obtain ⟨x, hx⟩ := E.mkElem F hF_lin hF_bd
    refine ⟨x, fun u => ?_⟩
    apply bimod_epair_eq_of_forall E
    intro φ
    rw [bimod_epair_sub_right]
    have hactR : D.actR u (θ φ) = θ (E.preR φ u) := by
      apply D.evalBilin_ext
      intro a b
      rw [D.eval_actR, hθ_eval, hθ_eval, E.lmul_assoc, E.epair_lmul]
    obtain ⟨ψu, hψu⟩ := hws_left φ u
    have hactL : D.actL u (θ φ) = D.mStar ψu + θ (E.preL u φ) := by
      apply D.evalBilin_ext
      intro a b
      have hlin := D.evalBilin_linear 1 (D.mStar ψu) (θ (E.preL u φ)) a b
      simp only [one_smul, one_mul] at hlin
      rw [D.eval_actL, hlin, hθ_eval, D.eval_mStar, hθ_eval, Der.deriv b u,
        E.lmul_add, bimod_epair_add_right, ← E.lmul_assoc, hψu (a * b),
        E.bimod_assoc, E.epair_rmul]
    have hcomm := congrArg (fun f : StrongDual ℂ D.CB2σ => f (θ φ)) (hM_comm u)
    change M (D.actR u (θ φ)) = M (D.actL u (θ φ)) at hcomm
    have h1 : E.epair φ (E.lmul u x) = E.epair φ (Der.toFun u) + E.epair φ (E.rmul x u) := by
      calc E.epair φ (E.lmul u x) = E.epair (E.preR φ u) x := E.epair_lmul φ u x
        _ = M (θ (E.preR φ u)) := hx (E.preR φ u)
        _ = M (D.actR u (θ φ)) := by rw [← hactR]
        _ = M (D.actL u (θ φ)) := hcomm
        _ = M (D.mStar ψu) + M (θ (E.preL u φ)) := by rw [hactL, map_add]
        _ = D.pair e ψu + E.epair (E.preL u φ) x := by
            rw [← D.pair_Δσ M ψu]
            exact congrArg (D.pair e ψu + ·) (hx (E.preL u φ)).symm
        _ = E.epair φ (E.lmul e (Der.toFun u)) + E.epair φ (E.rmul x u) := by
            rw [← hψu e, ← E.epair_rmul]
        _ = E.epair φ (Der.toFun u) + E.epair φ (E.rmul x u) := by rw [E.lmul_one]
    exact eq_sub_of_add_eq h1.symm
  · -- Backward direction `(←)`
    rintro ⟨e, he, hInner⟩
    let K : Submodule ℂ D.CB2σ := LinearMap.range D.mStar.toLinearMap
    have hmStar_lb : ∀ ψ : D.Pre, ‖ψ‖ ≤ ‖e‖ * ‖D.mStar ψ‖ := by
      intro ψ
      apply D.pair_norm_pre ψ (‖e‖ * ‖D.mStar ψ‖) (by positivity)
      intro a ha
      calc ‖D.pair a ψ‖ = ‖D.pair (a * e) ψ‖ := by rw [(he a).2]
        _ = ‖D.evalBilin (D.mStar ψ) a e‖ := by rw [D.eval_mStar]
        _ ≤ ‖D.mStar ψ‖ * ‖a‖ * ‖e‖ := D.evalBilin_bound (D.mStar ψ) a e
        _ ≤ ‖D.mStar ψ‖ * 1 * ‖e‖ := by
            apply mul_le_mul_of_nonneg_right _ (norm_nonneg e)
            exact mul_le_mul_of_nonneg_left ha (norm_nonneg _)
        _ = ‖e‖ * ‖D.mStar ψ‖ := by ring
    have hK_closed : IsClosed (K : Set D.CB2σ) := by
      rw [← isSeqClosed_iff_isClosed]
      intro u Φ hu hlim
      have hex : ∀ n, ∃ ψ : D.Pre, D.mStar ψ = u n := fun n => hu n
      choose ψ hψ using hex
      have hcauchy_u : CauchySeq u := hlim.cauchySeq
      have hcauchy_ψ : CauchySeq ψ := by
        rw [Metric.cauchySeq_iff] at hcauchy_u ⊢
        intro ε hε
        have he1 : 0 < ‖e‖ + 1 := by positivity
        obtain ⟨N, hN⟩ := hcauchy_u (ε / (‖e‖ + 1)) (div_pos hε he1)
        refine ⟨N, fun m hm n hn => ?_⟩
        rw [dist_eq_norm]
        have h1 : ‖ψ m - ψ n‖ ≤ ‖e‖ * ‖u m - u n‖ := by
          have := hmStar_lb (ψ m - ψ n)
          rwa [map_sub, hψ m, hψ n] at this
        have h2 : ‖u m - u n‖ < ε / (‖e‖ + 1) := by
          simpa [dist_eq_norm] using hN m hm n hn
        calc ‖ψ m - ψ n‖ ≤ ‖e‖ * ‖u m - u n‖ := h1
          _ ≤ (‖e‖ + 1) * ‖u m - u n‖ := mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _)
          _ < (‖e‖ + 1) * (ε / (‖e‖ + 1)) := mul_lt_mul_of_pos_left h2 he1
          _ = ε := mul_div_cancel₀ ε (ne_of_gt he1)
      obtain ⟨ψ₀, hψ₀⟩ := cauchySeq_tendsto_of_complete hcauchy_ψ
      have hlim' : Filter.Tendsto u Filter.atTop (nhds (D.mStar ψ₀)) := by
        have := (D.mStar.continuous.tendsto ψ₀).comp hψ₀
        simpa [Function.comp_def, hψ] using this
      have heq : Φ = D.mStar ψ₀ := tendsto_nhds_unique hlim hlim'
      exact ⟨ψ₀, heq.symm⟩
    have : IsClosed (K : Set D.CB2σ) := hK_closed
    let EPre : Type := D.CB2σ ⧸ K
    let q : D.CB2σ →L[ℂ] EPre :=
      K.mkQ.mkContinuous 1 (fun m => by rw [one_mul]; exact Submodule.Quotient.norm_mk_le K m)
    have hq_norm : ‖q‖ ≤ 1 := LinearMap.mkContinuous_norm_le _ zero_le_one _
    have hq_surj : Function.Surjective q := Submodule.Quotient.mk_surjective K
    have hq_ker : ∀ Φ : D.CB2σ, q Φ = 0 ↔ Φ ∈ K := fun Φ => Submodule.Quotient.mk_eq_zero K
    let liftQ_clm : ∀ {F : Type} [NormedAddCommGroup F] [NormedSpace ℂ F]
        (f : D.CB2σ →L[ℂ] F), K ≤ LinearMap.ker f.toLinearMap → EPre →L[ℂ] F :=
      fun {F} _ _ f hf =>
        (K.liftQ f.toLinearMap hf).mkContinuous ‖f‖ fun x =>
          le_of_forall_pos_le_add fun ε hε => by
            have hf1 : 0 < ‖f‖ + 1 := by positivity
            obtain ⟨m, rfl, hm⟩ := Submodule.Quotient.norm_mk_lt x (div_pos hε hf1)
            change ‖f m‖ ≤ ‖f‖ * ‖(Submodule.Quotient.mk m : EPre)‖ + ε
            calc ‖f m‖ ≤ ‖f‖ * ‖m‖ := f.le_opNorm m
              _ ≤ ‖f‖ * (‖(Submodule.Quotient.mk m : EPre)‖ + ε / (‖f‖ + 1)) :=
                  mul_le_mul_of_nonneg_left (le_of_lt hm) (norm_nonneg f)
              _ = ‖f‖ * ‖(Submodule.Quotient.mk m : EPre)‖ + ‖f‖ * (ε / (‖f‖ + 1)) := by ring
              _ ≤ ‖f‖ * ‖(Submodule.Quotient.mk m : EPre)‖ + ε := by
                  refine add_le_add le_rfl ?_
                  rw [mul_div_assoc', div_le_iff₀ hf1]
                  nlinarith [norm_nonneg f]
    have hliftQ_norm : ∀ {F : Type} [NormedAddCommGroup F] [NormedSpace ℂ F]
        (f : D.CB2σ →L[ℂ] F) (hf : K ≤ LinearMap.ker f.toLinearMap),
        ‖liftQ_clm f hf‖ ≤ ‖f‖ :=
      fun f hf => LinearMap.mkContinuous_norm_le _ (norm_nonneg f) _
    have hactR_pres : ∀ (a : D.A), K ≤ LinearMap.ker (q.comp (D.actR a)).toLinearMap := by
      intro a Φ hΦ
      obtain ⟨ψ, rfl⟩ := hΦ
      obtain ⟨ψ', hm', _⟩ := dba_mStar_actR D a ψ
      change q (D.actR a (D.mStar ψ)) = 0
      rw [hq_ker, hm']
      exact ⟨ψ', rfl⟩
    have hactL_pres : ∀ (a : D.A), K ≤ LinearMap.ker (q.comp (D.actL a)).toLinearMap := by
      intro a Φ hΦ
      obtain ⟨ψ, rfl⟩ := hΦ
      obtain ⟨ψ', hm', _⟩ := dba_mStar_actL D a ψ
      change q (D.actL a (D.mStar ψ)) = 0
      rw [hq_ker, hm']
      exact ⟨ψ', rfl⟩
    obtain ⟨CR, hCR⟩ := D.actR_norm
    obtain ⟨CL, hCL⟩ := D.actL_norm
    let preR_clm : D.A → EPre →L[ℂ] EPre := fun a =>
      liftQ_clm (q.comp (D.actR a)) (hactR_pres a)
    let preL_clm : D.A → EPre →L[ℂ] EPre := fun a =>
      liftQ_clm (q.comp (D.actL a)) (hactL_pres a)
    have hpreR_mk : ∀ (a : D.A) (Φ : D.CB2σ), preR_clm a (q Φ) = q (D.actR a Φ) :=
      fun _ _ => rfl
    have hpreL_mk : ∀ (a : D.A) (Φ : D.CB2σ), preL_clm a (q Φ) = q (D.actL a Φ) :=
      fun _ _ => rfl
    have hpreR_norm : ∀ a : D.A, ‖preR_clm a‖ ≤ max CR 0 * ‖a‖ := by
      intro a
      calc ‖preR_clm a‖ ≤ ‖q.comp (D.actR a)‖ := hliftQ_norm _ _
        _ ≤ ‖q‖ * ‖D.actR a‖ := q.opNorm_comp_le _
        _ ≤ 1 * ‖D.actR a‖ := mul_le_mul_of_nonneg_right hq_norm (norm_nonneg _)
        _ = ‖D.actR a‖ := one_mul _
        _ ≤ CR * ‖a‖ := hCR a
        _ ≤ max CR 0 * ‖a‖ := mul_le_mul_of_nonneg_right (le_max_left CR 0) (norm_nonneg a)
    have hactR_one : ∀ Φ : D.CB2σ, D.actR e Φ = Φ := fun Φ =>
      D.evalBilin_ext _ _ fun x y => by rw [D.eval_actR, (he x).1]
    have hactL_one : ∀ Φ : D.CB2σ, D.actL e Φ = Φ := fun Φ =>
      D.evalBilin_ext _ _ fun x y => by rw [D.eval_actL, (he y).2]
    have hactR_mul : ∀ (a b : D.A) (Φ : D.CB2σ), D.actR (a * b) Φ = D.actR b (D.actR a Φ) :=
      fun a b Φ => D.evalBilin_ext _ _ fun x y => by rw [D.eval_actR, D.eval_actR, D.eval_actR, mul_assoc]
    have hactL_mul : ∀ (a b : D.A) (Φ : D.CB2σ), D.actL (a * b) Φ = D.actL a (D.actL b Φ) :=
      fun a b Φ => D.evalBilin_ext _ _ fun x y => by rw [D.eval_actL, D.eval_actL, D.eval_actL, mul_assoc]
    have hactLR : ∀ (a b : D.A) (Φ : D.CB2σ), D.actL b (D.actR a Φ) = D.actR a (D.actL b Φ) :=
      fun a b Φ => D.evalBilin_ext _ _ fun x y => by rw [D.eval_actL, D.eval_actR, D.eval_actR, D.eval_actL]
    let Emod : DualUnitalBimodule D e := {
      EPre := EPre
      E := StrongDual ℂ EPre
      epair := fun φ x => x φ
      epair_linear_left := fun c φ₁ φ₂ x => by rw [map_add, map_smul, smul_eq_mul]
      epair_linear_right := fun _ _ _ _ => rfl
      epair_sep_E := fun x hx => ContinuousLinearMap.ext hx
      lmul := fun a x => x.comp (preR_clm a)
      rmul := fun x a => x.comp (preL_clm a)
      lmul_one := fun x => by
        ext φ; obtain ⟨Φ, rfl⟩ := hq_surj φ
        change x (preR_clm e (q Φ)) = x (q Φ)
        rw [hpreR_mk, hactR_one]
      rmul_one := fun x => by
        ext φ; obtain ⟨Φ, rfl⟩ := hq_surj φ
        change x (preL_clm e (q Φ)) = x (q Φ)
        rw [hpreL_mk, hactL_one]
      lmul_assoc := fun a b x => by
        ext φ; obtain ⟨Φ, rfl⟩ := hq_surj φ
        change x (preR_clm (a * b) (q Φ)) = x (preR_clm b (preR_clm a (q Φ)))
        rw [hpreR_mk, hpreR_mk, hpreR_mk, hactR_mul]
      rmul_assoc := fun x a b => by
        ext φ; obtain ⟨Φ, rfl⟩ := hq_surj φ
        change x (preL_clm (a * b) (q Φ)) = x (preL_clm a (preL_clm b (q Φ)))
        rw [hpreL_mk, hpreL_mk, hpreL_mk, hactL_mul]
      bimod_assoc := fun a x b => by
        ext φ; obtain ⟨Φ, rfl⟩ := hq_surj φ
        change x (preL_clm b (preR_clm a (q Φ))) = x (preR_clm a (preL_clm b (q Φ)))
        rw [hpreR_mk, hpreL_mk, hpreL_mk, hpreR_mk, hactLR]
      lmul_add := fun a x y => by ext φ; rfl
      rmul_add := fun x y a => by ext φ; rfl
      preR := fun φ a => preR_clm a φ
      preL := fun a φ => preL_clm a φ
      epair_lmul := fun _ _ _ => rfl
      epair_rmul := fun _ _ _ => rfl
      lmul_bound := by
        refine ⟨max CR 0, le_max_right CR 0, fun φ a x => ?_⟩
        change ‖x (preR_clm a φ)‖ ≤ max CR 0 * ‖φ‖ * ‖a‖ * ‖x‖
        calc ‖x (preR_clm a φ)‖ ≤ ‖x‖ * ‖preR_clm a φ‖ := x.le_opNorm _
          _ ≤ ‖x‖ * (‖preR_clm a‖ * ‖φ‖) :=
              mul_le_mul_of_nonneg_left ((preR_clm a).le_opNorm φ) (norm_nonneg x)
          _ ≤ ‖x‖ * ((max CR 0 * ‖a‖) * ‖φ‖) := by
              apply mul_le_mul_of_nonneg_left _ (norm_nonneg x)
              exact mul_le_mul_of_nonneg_right (hpreR_norm a) (norm_nonneg φ)
          _ = max CR 0 * ‖φ‖ * ‖a‖ * ‖x‖ := by ring
      mkElem := fun f hlin hbd =>
        let fLin : EPre →ₗ[ℂ] ℂ := {
          toFun := f
          map_add' := fun φ₁ φ₂ => by simpa using hlin 1 φ₁ φ₂
          map_smul' := fun c φ => by
            have h0 : f 0 = 0 := by
              have h := hlin 1 0 0
              simp only [one_smul, add_zero, one_mul] at h
              linear_combination -h
            have := hlin c φ 0
            simpa [h0] using this
        }
        ⟨fLin.mkContinuous (Classical.choose hbd) (Classical.choose_spec hbd), fun _ => rfl⟩
    }
    let δ : D.A → StrongDual ℂ D.CB2σ := fun a =>
      D.dualActL a (D.diagElem e) - D.dualActR (D.diagElem e) a
    have hδ_ker : ∀ a : D.A, K ≤ LinearMap.ker (δ a).toLinearMap := by
      intro a Φ hΦ
      obtain ⟨ψ, rfl⟩ := hΦ
      change D.diagElem e (D.actR a (D.mStar ψ)) - D.diagElem e (D.actL a (D.mStar ψ)) = 0
      rw [D.diagElem_eval, D.diagElem_eval, D.eval_actR, D.eval_actL, D.eval_mStar, D.eval_mStar,
        (he a).2, (he a).2, (he a).1, (he a).1, sub_self]
    let DerFun : D.A → Emod.E := fun a => liftQ_clm (δ a) (hδ_ker a)
    have hDerFun_mk : ∀ (a : D.A) (Φ : D.CB2σ),
        DerFun a (q Φ) = D.evalBilin Φ a e - D.evalBilin Φ e a := by
      intro a Φ
      change D.diagElem e (D.actR a Φ) - D.diagElem e (D.actL a Φ) = _
      rw [D.diagElem_eval, D.diagElem_eval, D.eval_actR, D.eval_actL, (he a).2, (he a).1]
    let Der : WeakStarBoundedDeriv D e Emod := {
      toFun := DerFun
      map_linear := fun c a b => by
        ext φ; obtain ⟨Φ, rfl⟩ := hq_surj φ
        change DerFun (c • a + b) (q Φ) = c * DerFun a (q Φ) + DerFun b (q Φ)
        rw [hDerFun_mk, hDerFun_mk, hDerFun_mk]
        rw [← D.pair_sliceR, ← D.pair_sliceL, D.pair_linear_left, D.pair_linear_left,
          D.pair_sliceR, D.pair_sliceR, D.pair_sliceL, D.pair_sliceL]
        ring
      deriv := fun a b => by
        ext φ; obtain ⟨Φ, rfl⟩ := hq_surj φ
        change DerFun (a * b) (q Φ) = DerFun b (preR_clm a (q Φ)) + DerFun a (preL_clm b (q Φ))
        rw [hDerFun_mk, hpreR_mk, hpreL_mk, hDerFun_mk, hDerFun_mk]
        simp only [D.eval_actR, D.eval_actL, (he a).2, (he b).1]
        ring
      bound := by
        refine ⟨(max CR 0 + max CL 0) * ‖D.diagElem e‖, by positivity, fun a => ?_⟩
        calc ‖DerFun a‖ ≤ ‖δ a‖ := hliftQ_norm _ _
          _ ≤ ‖D.dualActL a (D.diagElem e)‖ + ‖D.dualActR (D.diagElem e) a‖ := norm_sub_le _ _
          _ ≤ ‖D.diagElem e‖ * ‖D.actR a‖ + ‖D.diagElem e‖ * ‖D.actL a‖ :=
              add_le_add ((D.diagElem e).opNorm_comp_le _) ((D.diagElem e).opNorm_comp_le _)
          _ ≤ ‖D.diagElem e‖ * (max CR 0 * ‖a‖) + ‖D.diagElem e‖ * (max CL 0 * ‖a‖) := by
              refine add_le_add ?_ ?_
              · apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
                exact le_trans (hCR a) (mul_le_mul_of_nonneg_right (le_max_left CR 0) (norm_nonneg a))
              · apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
                exact le_trans (hCL a) (mul_le_mul_of_nonneg_right (le_max_left CL 0) (norm_nonneg a))
          _ = (max CR 0 + max CL 0) * ‖D.diagElem e‖ * ‖a‖ := by ring
      weakStarCont := fun φ => by
        obtain ⟨Φ, rfl⟩ := hq_surj φ
        refine ⟨D.sliceR e Φ - D.sliceL e Φ, fun a => ?_⟩
        change DerFun a (q Φ) = D.pair a (D.sliceR e Φ - D.sliceL e Φ)
        rw [hDerFun_mk, dba_pair_sub_right, D.pair_sliceR, D.pair_sliceL]
    }
    obtain ⟨x, hx⟩ := hInner Emod Der
    let M : StrongDual ℂ D.CB2σ := D.diagElem e - x.comp q
    refine ⟨M, ?_, ?_⟩
    · intro a
      ext Φ
      have hxa := congrArg (fun f : Emod.E => f (q Φ)) (hx a)
      change DerFun a (q Φ) = x (preR_clm a (q Φ)) - x (preL_clm a (q Φ)) at hxa
      rw [hpreR_mk, hpreL_mk] at hxa
      change M (D.actR a Φ) = M (D.actL a Φ)
      have hsub : M (D.actR a Φ) - M (D.actL a Φ) = 0 := by
        have h1 : M (D.actR a Φ) - M (D.actL a Φ) =
            DerFun a (q Φ) - (x (q (D.actR a Φ)) - x (q (D.actL a Φ))) := by
          change (D.diagElem e (D.actR a Φ) - x (q (D.actR a Φ))) -
              (D.diagElem e (D.actL a Φ) - x (q (D.actL a Φ))) = _
          rw [hDerFun_mk, D.diagElem_eval, D.diagElem_eval, D.eval_actR, D.eval_actL,
            (he a).2, (he a).1]
          ring
        rw [h1, hxa, sub_self]
      exact sub_eq_zero.mp hsub
    · have hΔ : D.Δσ M = e := by
        apply dba_pair_eq_of_forall D
        intro ψ
        rw [D.pair_Δσ]
        change D.diagElem e (D.mStar ψ) - x (q (D.mStar ψ)) = D.pair e ψ
        have hq0 : q (D.mStar ψ) = 0 := (hq_ker _).mpr ⟨ψ, rfl⟩
        rw [hq0, map_zero, sub_zero, D.diagElem_eval, D.eval_mStar, (he e).1]
      intro a
      rw [hΔ, (he a).2]

/-- Theorem 3(3) (Norm-1 operator normal, virtual diagonal mechanisms):
(a) Discrete amenable: `d_φ = ∑_s φ(s)(δ_s ⊗ δ_s)` commutes identically with every `u : G → ℂ`
    and contracts to `φ`.
(b) Compact conjugation-invariant Haar diagonal: if `V` is conjugation-invariant with
    `0 < μ V < ∞` under a left- and right-invariant measure `μ`, then
    `(μ V).toReal⁻¹ * (μ (V ∩ (fun t => x⁻¹ * t * x) ⁻¹' V)).toReal = 1` for all `x ∈ G`.
(c) Abelian contractive restriction: if `ι : C →L[ℂ] B` has `‖ι‖ ≤ 1`, `‖M₀‖ ≤ 1`,
    and `‖Δ(M₀ ∘ ι)‖ = 1` with `‖Δ‖ ≤ 1`, then `‖M₀.comp ι‖ = 1`. -/
theorem thm_3_3_norm1_diagonals_proved :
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
      ‖M₀.comp ι‖ = 1) := by
  refine ⟨?_, ?_, ?_⟩
  · intro G _ φ u
    constructor
    · intro x y
      unfold diagLeftAct diagRightAct discreteDiag
      split_ifs with hxy
      · subst hxy; exact mul_comm _ _
      · rw [mul_zero, zero_mul]
    · intro x
      unfold diagContract discreteDiag
      exact ite_eq_left rfl
  · intro G _ _ μ V h0 htop hconj x
    rw [hconj x, Set.inter_self]
    exact inv_mul_cancel₀ (ENNReal.toReal_ne_zero.mpr ⟨h0, htop⟩)
  · intro C B A _ _ _ _ _ _ ι M₀ Δ hι hM₀ hΔ hΔM
    apply le_antisymm
    · calc ‖M₀.comp ι‖ ≤ ‖M₀‖ * ‖ι‖ := M₀.opNorm_comp_le ι
        _ ≤ 1 * 1 := mul_le_mul hM₀ hι (norm_nonneg ι) zero_le_one
        _ = 1 := one_mul 1
    · calc (1 : ℝ) = ‖Δ (M₀.comp ι)‖ := hΔM.symm
        _ ≤ ‖Δ‖ * ‖M₀.comp ι‖ := Δ.le_opNorm _
        _ ≤ 1 * ‖M₀.comp ι‖ := mul_le_mul_of_nonneg_right hΔ (norm_nonneg _)
        _ = ‖M₀.comp ι‖ := one_mul _

/-- Non-vacuity witness for `DualBanachAlg` (realized concretely on `ℂ`). -/
theorem dualBanachAlg_nonempty_proved : Nonempty DualBanachAlg := by
  refine ⟨{
    Pre := ℂ
    A := ℂ
    mul_bound := ⟨1, fun a b => by rw [norm_mul, one_mul]⟩
    pair := fun a ψ => a * ψ
    pair_linear_left := fun c a b ψ => by simp only [smul_eq_mul]; ring
    pair_linear_right := fun c a ψ₁ ψ₂ => by simp only [smul_eq_mul]; ring
    pair_sep_A := fun a ha => by simpa using ha 1
    pair_bound := fun a ψ => by rw [norm_mul]
    pair_norm_pre := fun ψ r _ h => by simpa using h 1 (by simp)
    mul_weakStar_left := fun b ψ => ⟨b * ψ, fun a => by ring⟩
    mul_weakStar_right := fun a ψ => ⟨a * ψ, fun b => by ring⟩
    CB2σ := ℂ
    evalBilin := fun Φ a b => Φ * a * b
    evalBilin_linear := fun c Φ Ψ a b => by simp only [smul_eq_mul]; ring
    evalBilin_ext := fun Φ Ψ h => by simpa using h 1 1
    evalBilin_bound := fun Φ a b => by rw [norm_mul, norm_mul]
    actL := fun a => ContinuousLinearMap.smulRight (ContinuousLinearMap.id ℂ ℂ) a
    actR := fun a => ContinuousLinearMap.smulRight (ContinuousLinearMap.id ℂ ℂ) a
    eval_actL := fun a Φ x y => by simp only [ContinuousLinearMap.smulRight_apply,
      ContinuousLinearMap.id_apply, smul_eq_mul]; ring
    eval_actR := fun a Φ x y => by simp only [ContinuousLinearMap.smulRight_apply,
      ContinuousLinearMap.id_apply, smul_eq_mul]; ring
    actL_norm := ⟨1, fun a => by
      rw [one_mul]
      refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg a) fun Φ => ?_
      simp only [ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.id_apply,
        smul_eq_mul, norm_mul]
      rw [mul_comm]⟩
    actR_norm := ⟨1, fun a => by
      rw [one_mul]
      refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg a) fun Φ => ?_
      simp only [ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.id_apply,
        smul_eq_mul, norm_mul]
      rw [mul_comm]⟩
    mStar := ContinuousLinearMap.id ℂ ℂ
    eval_mStar := fun ψ a b => by simp only [ContinuousLinearMap.id_apply]; ring
    Δσ := fun M => M 1
    pair_Δσ := fun M ψ => by
      have h := M.map_smul ψ 1
      simp only [smul_eq_mul, mul_one] at h
      rw [ContinuousLinearMap.id_apply, h, mul_comm]
    diagElem := fun e => ContinuousLinearMap.smulRight (ContinuousLinearMap.id ℂ ℂ) (e * e)
    diagElem_eval := fun e Φ => by
      simp only [ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.id_apply,
        smul_eq_mul]; ring
    sliceR := fun e Φ => Φ * e
    sliceL := fun e Φ => Φ * e
    pair_sliceR := fun e Φ a => by ring
    pair_sliceL := fun e Φ a => by ring
    mkForm := fun f C _ hbd hL hR => by
      refine ⟨f 1 1, fun a b => ?_, ?_⟩
      · obtain ⟨ψ1, hψ1⟩ := hL 1
        obtain ⟨ψb, hψb⟩ := hR a
        have ha1 : f a 1 = a * f 1 1 := by
          rw [hψ1 a, hψ1 1, one_mul]
        have hab : f a b = f a 1 * b := by
          rw [hψb b, hψb 1, one_mul, mul_comm]
        rw [hab, ha1]; ring
      · simpa using hbd 1 1
  }⟩

end Rsw084
