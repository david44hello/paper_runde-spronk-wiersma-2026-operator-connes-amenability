/-
Copyright (c) 2026 Dave Goel.
Licensed under the Apache License, Version 2.0. See LICENSE and NOTICE.
-/
module

public import Mathlib.Algebra.Algebra.Basic
public import Mathlib.RingTheory.Ideal.Quotient.Basic
public import Mathlib.Tactic.Group
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Ring
public import Mathlib.Topology.Connected.Basic
public import Mathlib.Topology.ContinuousMap.Algebra
public import Rsw084.Defs.Derivations

/-!
# Proofs for Lemma 2.1, Proposition 2.2, Proposition 3.3, Proposition 4.5, and Theorem 1
-/

@[expose] public section

namespace Rsw084

/-- Lemma 2.1 (`lem:quotient`): ideal-quotient algebra surjection, derivation pullback along a
surjective algebra map `q : A → Q`, and vanishing of every inner derivation on a commutative
quotient `Q`. -/
theorem lem_2_1_quotient_proved {A E : Type} [CommRing A] [Algebra ℂ A]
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
      IsInnerBimoduleDerivation (fun a b => a * b) (fun b a => b * a) Dself → Dself = 0) := by
  intro q
  have hsurj : Function.Surjective q := Ideal.Quotient.mk_surjective
  refine ⟨hsurj, ?_, ?_, ?_⟩
  · intro hD a b
    change D (q (a * b)) = lmulQ (q a) (D (q b)) + rmulQ (D (q a)) (q b)
    rw [map_mul, hD]
  · rintro ⟨x, hx⟩
    refine ⟨x, fun y => ?_⟩
    obtain ⟨a, rfl⟩ := hsurj y
    exact hx a
  · intro Dself ⟨x, hx⟩
    ext y
    change Dself y = 0
    have hy := hx y
    dsimp only at hy
    rw [hy, mul_comm, sub_self]

/-- Proposition 2.2 (`prop:sl2r`) & Proposition 4.5 (`prop:case2`) Steps 2–4:
on any `AdditiveQuotientData` `Q`, the continuous linear operator `D : Q → Q` acting by `t` on
`V_t` (`t ∈ [0, δ)`) is a nonzero continuous derivation (hence NOT inner on the commutative
algebra `Q`). -/
theorem additive_quotient_nonzero_noninner_deriv_proved (Q : AdditiveQuotientData) :
    IsBimoduleDerivation (fun a b : Q.Q => a * b) (fun b a : Q.Q => b * a) Q.D ∧
    Q.D ≠ 0 ∧
    ¬ IsInnerBimoduleDerivation (fun a b : Q.Q => a * b) (fun b a : Q.Q => b * a) Q.D := by
  let S : Submodule ℂ Q.Q := ⨆ t ∈ Set.Ico (0 : ℝ) Q.δ, Q.V t
  have hbase : ∀ t₁ ∈ Set.Ico (0 : ℝ) Q.δ, ∀ u ∈ Q.V t₁,
      ∀ t₂ ∈ Set.Ico (0 : ℝ) Q.δ, ∀ v ∈ Q.V t₂,
      Q.D (u * v) = u * Q.D v + Q.D u * v := by
    intro t₁ ht₁ u hu t₂ ht₂ v hv
    rw [Q.D_on_V t₁ ht₁.1 ht₁.2 u hu, Q.D_on_V t₂ ht₂.1 ht₂.2 v hv]
    by_cases hlt : t₁ + t₂ < Q.δ
    · have huv : u * v ∈ Q.V (t₁ + t₂) :=
        Q.mul_add_lt t₁ t₂ ht₁.1 ht₁.2 ht₂.1 ht₂.2 hlt u hu v hv
      rw [Q.D_on_V (t₁ + t₂) (add_nonneg ht₁.1 ht₂.1) hlt (u * v) huv]
      rw [Complex.ofReal_add, add_smul, smul_mul_assoc, mul_smul_comm, add_comm]
    · push Not at hlt
      have huv : u * v = 0 := Q.mul_add_ge t₁ t₂ ht₁.1 ht₁.2 ht₂.1 ht₂.2 hlt u hu v hv
      rw [huv, map_zero, mul_smul_comm, smul_mul_assoc, huv, smul_zero, smul_zero, add_zero]
  have hstep1 : ∀ t₁ ∈ Set.Ico (0 : ℝ) Q.δ, ∀ u ∈ Q.V t₁,
      ∀ v ∈ S, Q.D (u * v) = u * Q.D v + Q.D u * v := by
    intro t₁ ht₁ u hu
    let P : Submodule ℂ Q.Q := {
      carrier := {v | Q.D (u * v) = u * Q.D v + Q.D u * v}
      add_mem' := fun {x y} hx hy => by
        change Q.D (u * (x + y)) = u * Q.D (x + y) + Q.D u * (x + y)
        change Q.D (u * x) = u * Q.D x + Q.D u * x at hx
        change Q.D (u * y) = u * Q.D y + Q.D u * y at hy
        rw [mul_add, map_add, map_add, mul_add, mul_add, hx, hy]; abel
      zero_mem' := by simp
      smul_mem' := fun c {x} hx => by
        change Q.D (u * (c • x)) = u * Q.D (c • x) + Q.D u * (c • x)
        change Q.D (u * x) = u * Q.D x + Q.D u * x at hx
        rw [mul_smul_comm, map_smul, map_smul, mul_smul_comm, mul_smul_comm, ← smul_add, hx]
    }
    have hle : S ≤ P := iSup₂_le fun t₂ ht₂ v hv => hbase t₁ ht₁ u hu t₂ ht₂ v hv
    exact fun v hv => hle hv
  have hstep2 : ∀ t₁ ∈ Set.Ico (0 : ℝ) Q.δ, ∀ u ∈ Q.V t₁,
      ∀ v : Q.Q, Q.D (u * v) = u * Q.D v + Q.D u * v := by
    intro t₁ ht₁ u hu
    have hcontL : Continuous (fun v : Q.Q => Q.D (u * v)) :=
      Q.D_cont.comp (Q.sep_cont_mul_left u)
    have hcontR : Continuous (fun v : Q.Q => u * Q.D v + Q.D u * v) :=
      ((Q.sep_cont_mul_left u).comp Q.D_cont).add (Q.sep_cont_mul_left (Q.D u))
    have hcl : IsClosed {v : Q.Q | Q.D (u * v) = u * Q.D v + Q.D u * v} :=
      isClosed_eq hcontL hcontR
    have hsub : (S : Set Q.Q) ⊆ {v : Q.Q | Q.D (u * v) = u * Q.D v + Q.D u * v} :=
      fun w hw => hstep1 t₁ ht₁ u hu w hw
    exact fun v => closure_minimal hsub hcl (Q.span_dense v)
  have hstep3 : ∀ u ∈ S, ∀ v : Q.Q, Q.D (u * v) = u * Q.D v + Q.D u * v := by
    intro u hu v
    let P : Submodule ℂ Q.Q := {
      carrier := {u | Q.D (u * v) = u * Q.D v + Q.D u * v}
      add_mem' := fun {x y} hx hy => by
        change Q.D ((x + y) * v) = (x + y) * Q.D v + Q.D (x + y) * v
        change Q.D (x * v) = x * Q.D v + Q.D x * v at hx
        change Q.D (y * v) = y * Q.D v + Q.D y * v at hy
        rw [add_mul, map_add, map_add, add_mul, add_mul, hx, hy]; abel
      zero_mem' := by simp
      smul_mem' := fun c {x} hx => by
        change Q.D ((c • x) * v) = (c • x) * Q.D v + Q.D (c • x) * v
        change Q.D (x * v) = x * Q.D v + Q.D x * v at hx
        rw [smul_mul_assoc, map_smul, map_smul, smul_mul_assoc, smul_mul_assoc, ← smul_add, hx]
    }
    have hle : S ≤ P := iSup₂_le fun t₁ ht₁ w hw => hstep2 t₁ ht₁ w hw v
    exact hle hu
  have hderiv : IsBimoduleDerivation (fun a b : Q.Q => a * b) (fun b a : Q.Q => b * a) Q.D := by
    intro a b
    have hcontL : Continuous (fun u : Q.Q => Q.D (u * b)) :=
      Q.D_cont.comp (Q.sep_cont_mul_right b)
    have hcontR : Continuous (fun u : Q.Q => u * Q.D b + Q.D u * b) :=
      (Q.sep_cont_mul_right (Q.D b)).add ((Q.sep_cont_mul_right b).comp Q.D_cont)
    have hcl : IsClosed {u : Q.Q | Q.D (u * b) = u * Q.D b + Q.D u * b} :=
      isClosed_eq hcontL hcontR
    have hsub : (S : Set Q.Q) ⊆ {u : Q.Q | Q.D (u * b) = u * Q.D b + Q.D u * b} :=
      fun u hu => hstep3 u hu b
    exact closure_minimal hsub hcl (Q.span_dense a)
  have hDne : Q.D ≠ 0 := by
    intro h0
    obtain ⟨t, ht0, htδ, u, huV, hu0⟩ := Q.nontrivial_pos
    have hDu : Q.D u = (t : ℂ) • u := Q.D_on_V t (le_of_lt ht0) htδ u huV
    rw [h0, LinearMap.zero_apply] at hDu
    have htC : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ne_of_gt ht0)
    exact hu0 ((smul_eq_zero.mp hDu.symm).resolve_left htC)
  have hnotInner : ¬ IsInnerBimoduleDerivation (fun a b : Q.Q => a * b) (fun b a : Q.Q => b * a) Q.D := by
    rintro ⟨x, hx⟩
    apply hDne
    ext a
    change Q.D a = 0
    have ha := hx a
    dsimp only at ha
    rw [ha, mul_comm, sub_self]
  exact ⟨hderiv, hDne, hnotInner⟩

/-- Proposition 2.2 (`prop:sl2r`): direct Bargmann-parameterized (`s ∈ (0, 1]`, `t = 1 - s`)
quotient-derivation theorem for `SL(2, ℝ)` via Repka's tensor-product law. -/
theorem prop_2_2_sl2r_proved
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
    ¬ IsInnerBimoduleDerivation (fun a b : Q => a * b) (fun b a : Q => b * a) D := by
  have hsup : (⨆ t ∈ Set.Ico (0 : ℝ) 1, V (1 - t)) = (⨆ s ∈ Set.Ioc (0 : ℝ) 1, V s) := by
    apply le_antisymm
    · refine iSup₂_le fun t ht => ?_
      exact le_iSup₂_of_le (1 - t) ⟨by linarith [ht.2], by linarith [ht.1]⟩ le_rfl
    · refine iSup₂_le fun s hs => ?_
      have h1 : V s = V (1 - (1 - s)) := by congr 1; ring
      rw [h1]
      exact le_iSup₂_of_le (1 - s) ⟨by linarith [hs.2], by linarith [hs.1]⟩ le_rfl
  let Qdata : AdditiveQuotientData := {
    Q := Q
    sep_cont_mul_left := hL
    sep_cont_mul_right := hR
    δ := 1
    δ_pos := zero_lt_one
    D := D
    D_cont := hD
    V := fun t => V (1 - t)
    D_on_V := fun t ht0 ht1 u hu => by
      have h := hDV (1 - t) (by linarith) (by linarith) u hu
      simpa [sub_sub_cancel] using h
    mul_add_lt := fun t₁ t₂ ht₁0 ht₁1 ht₂0 ht₂1 hlt u hu v hv => by
      have h := hRepka_gt (1 - t₁) (1 - t₂) (by linarith) (by linarith)
        (by linarith) (by linarith) (by linarith) u hu v hv
      have heq : 1 - t₁ + (1 - t₂) - 1 = 1 - (t₁ + t₂) := by ring
      rwa [heq] at h
    mul_add_ge := fun t₁ t₂ ht₁0 ht₁1 ht₂0 ht₂1 hge u hu v hv =>
      hRepka_le (1 - t₁) (1 - t₂) (by linarith) (by linarith)
        (by linarith) (by linarith) (by linarith) u hu v hv
    span_dense := hsup.symm ▸ hdense
    nontrivial_pos := by
      obtain ⟨s, hs0, hs1, u, huV, hu0⟩ := hnontriv
      refine ⟨1 - s, by linarith, by linarith, u, ?_, hu0⟩
      simpa [sub_sub_cancel] using huV
  }
  exact additive_quotient_nonzero_noninner_deriv_proved Qdata

/-- Proposition 3.3 (`prop:case1`): for ANY connected topological space `G` and any
`ConnectedIdealSplitting G` (`A = I ⊕ B ⊆ C(G, ℂ)` with `I ≠ {0}` and `1 ∈ B`), the projection
`p₁ : A → I` into the twisted bimodule `(a · x = a x, x · a = x p₂(a))` satisfies the derivation
identity on `A` and CANNOT be inner (`x² = x` forces `x ∈ {0, 1}` by connectedness of `G`). -/
theorem prop_3_3_case1_proved {G : Type} [TopologicalSpace G] [ConnectedSpace G]
    (S : ConnectedIdealSplitting G) :
    (∀ a₁ ∈ S.A, ∀ a₂ ∈ S.A,
      S.p1 (a₁ * a₂) = a₁ * S.p1 a₂ + S.p1 a₁ * S.p2 a₂) ∧
    ¬ ∃ x : C(G, ℂ), x ∈ S.I ∧ ∀ a ∈ S.A, S.p1 a = a * x - x * S.p2 a := by
  constructor
  · intro a₁ ha₁ a₂ ha₂
    have ha₁₂ : a₁ * a₂ ∈ S.A := S.A.mul_mem ha₁ ha₂
    have hmul : a₁ * a₂ = (a₁ * S.p1 a₂ + S.p1 a₁ * S.p2 a₂) + S.p2 a₁ * S.p2 a₂ := by
      calc a₁ * a₂ = a₁ * (S.p1 a₂ + S.p2 a₂) := by rw [S.decomp a₂ ha₂]
        _ = a₁ * S.p1 a₂ + a₁ * S.p2 a₂ := mul_add _ _ _
        _ = a₁ * S.p1 a₂ + (S.p1 a₁ + S.p2 a₁) * S.p2 a₂ := by rw [S.decomp a₁ ha₁]
        _ = (a₁ * S.p1 a₂ + S.p1 a₁ * S.p2 a₂) + S.p2 a₁ * S.p2 a₂ := by rw [add_mul, add_assoc]
    have hI_mem : a₁ * S.p1 a₂ + S.p1 a₁ * S.p2 a₂ ∈ S.I := by
      refine S.I.add_mem (S.mul_in_I a₁ ha₁ (S.p1 a₂) (S.p1_mem a₂ ha₂)) ?_
      rw [mul_comm]
      exact S.mul_in_I (S.p2 a₂) (S.B_sub_A _ (S.p2_mem a₂ ha₂)) (S.p1 a₁) (S.p1_mem a₁ ha₁)
    have hB_mem : S.p2 a₁ * S.p2 a₂ ∈ S.B := S.B.mul_mem (S.p2_mem a₁ ha₁) (S.p2_mem a₂ ha₂)
    have hdiff_eq : S.p1 (a₁ * a₂) - (a₁ * S.p1 a₂ + S.p1 a₁ * S.p2 a₂) =
        S.p2 a₁ * S.p2 a₂ - S.p2 (a₁ * a₂) := by
      have h1 : S.p1 (a₁ * a₂) + S.p2 (a₁ * a₂) =
          (a₁ * S.p1 a₂ + S.p1 a₁ * S.p2 a₂) + S.p2 a₁ * S.p2 a₂ :=
        (S.decomp (a₁ * a₂) ha₁₂).trans hmul
      exact sub_eq_iff_eq_add.mpr (by rw [sub_add_eq_add_sub, add_comm (S.p2 a₁ * S.p2 a₂), ← h1]; abel)
    have hdiff_I : S.p1 (a₁ * a₂) - (a₁ * S.p1 a₂ + S.p1 a₁ * S.p2 a₂) ∈ S.I :=
      S.I.sub_mem (S.p1_mem (a₁ * a₂) ha₁₂) hI_mem
    have hdiff_B : S.p1 (a₁ * a₂) - (a₁ * S.p1 a₂ + S.p1 a₁ * S.p2 a₂) ∈ S.B := by
      rw [hdiff_eq]
      exact S.B.sub_mem hB_mem (S.p2_mem (a₁ * a₂) ha₁₂)
    exact sub_eq_zero.mp (S.inter_eq_zero _ hdiff_I hdiff_B)
  · rintro ⟨x, hxI, hx⟩
    have hu_eq : ∀ u ∈ S.I, u = u * x := by
      intro u hu
      have h := hx u (S.I_sub_A u hu)
      rw [S.p1_on_I u hu, S.p2_on_I u hu, mul_zero, sub_zero] at h
      exact h
    have hxx : x * x = x := (hu_eq x hxI).symm
    have hpt : ∀ g : G, x g = 0 ∨ x g = 1 := by
      intro g
      have hg : x g * x g = x g := congrArg (fun f : C(G, ℂ) => f g) hxx
      have hfac : x g * (x g - 1) = 0 := by linear_combination hg
      rcases mul_eq_zero.mp hfac with h0 | h1
      · exact Or.inl h0
      · exact Or.inr (sub_eq_zero.mp h1)
    let U0 : Set G := {g : G | x g = 0}
    have hU0_closed : IsClosed U0 := isClosed_singleton.preimage x.continuous
    have hU0_compl : U0ᶜ = {g : G | x g = 1} := by
      ext g
      change ¬ x g = 0 ↔ x g = 1
      constructor
      · intro h0; exact (hpt g).resolve_left h0
      · intro h1; rw [h1]; exact one_ne_zero
    have hU0_open : IsOpen U0 := by
      rw [← isClosed_compl_iff, hU0_compl]
      exact isClosed_singleton.preimage x.continuous
    rcases isClopen_iff.mp ⟨hU0_closed, hU0_open⟩ with hemp | huniv
    · have hx1 : x = 1 := by
        ext g
        have hg : g ∉ U0 := by rw [hemp]; exact Set.notMem_empty g
        exact (hpt g).resolve_left hg
      have h1zero : (1 : C(G, ℂ)) = 0 := S.inter_eq_zero 1 (hx1 ▸ hxI) S.B.one_mem
      obtain ⟨f, hfI, hf0⟩ := S.I_nontrivial
      apply hf0
      calc f = f * 1 := (mul_one f).symm
        _ = f * 0 := by rw [h1zero]
        _ = 0 := mul_zero f
    · have hx0 : x = 0 := by
        ext g
        have hg : g ∈ U0 := by rw [huniv]; trivial
        exact hg
      obtain ⟨f, hfI, hf0⟩ := S.I_nontrivial
      apply hf0
      calc f = f * x := hu_eq f hfI
        _ = f * 0 := by rw [hx0]
        _ = 0 := mul_zero f

/-- Proposition 4.5 (`prop:case2`): Step 1 commutation homomorphism `ψ_g(xy) = ψ_g(y) ψ_g(x)`
(centralizing `π_K⁻¹(S')` in `G`) AND Steps 2–4 additive Dauns–Hofmann quotient derivation. -/
theorem prop_4_5_case2_proved :
    (∀ {S G : Type} [Group S] [Group G] (γ : S →* G) (K : Subgroup G) [K.Normal],
      (∀ (x : S), ∀ k ∈ K, γ x * k = k * γ x) →
      ∀ (g : G), (∀ x : S, γ x * g * (γ x)⁻¹ * g⁻¹ ∈ K) →
      (∃ φ : S →* K, ∀ x : S, (φ x : G) = (γ x * g * (γ x)⁻¹ * g⁻¹)⁻¹) ∧
      ((∀ φ : S →* K, ∀ x : S, φ x = 1) → ∀ x : S, γ x * g = g * γ x)) ∧
    (∀ Q : AdditiveQuotientData,
      IsBimoduleDerivation (fun a b : Q.Q => a * b) (fun b a : Q.Q => b * a) Q.D ∧
      Q.D ≠ 0 ∧
      ¬ IsInnerBimoduleDerivation (fun a b : Q.Q => a * b) (fun b a : Q.Q => b * a) Q.D) := by
  refine ⟨?_, additive_quotient_nonzero_noninner_deriv_proved⟩
  intro S G _ _ γ K _ hcomm g hK
  let φ : S →* K := {
    toFun := fun x => ⟨(γ x * g * (γ x)⁻¹ * g⁻¹)⁻¹, K.inv_mem (hK x)⟩
    map_one' := by ext; simp
    map_mul' := fun x y => by
      ext
      change (γ (x * y) * g * (γ (x * y))⁻¹ * g⁻¹)⁻¹ =
        (γ x * g * (γ x)⁻¹ * g⁻¹)⁻¹ * (γ y * g * (γ y)⁻¹ * g⁻¹)⁻¹
      have hψ : γ (x * y) * g * (γ (x * y))⁻¹ * g⁻¹ =
          (γ y * g * (γ y)⁻¹ * g⁻¹) * (γ x * g * (γ x)⁻¹ * g⁻¹) := by
        have hstep : γ (x * y) * g * (γ (x * y))⁻¹ * g⁻¹ =
            γ x * (γ y * g * (γ y)⁻¹ * g⁻¹) * (γ x)⁻¹ * (γ x * g * (γ x)⁻¹ * g⁻¹) := by
          rw [map_mul, mul_inv_rev]
          group
        rw [hstep, hcomm x _ (hK y)]
        group
      rw [hψ, mul_inv_rev]
  }
  refine ⟨⟨φ, fun _ => rfl⟩, fun htriv x => ?_⟩
  have h1 : (φ x : G) = 1 := congrArg Subtype.val (htriv φ x)
  have h2 : γ x * g * (γ x)⁻¹ * g⁻¹ = 1 := inv_eq_one.mp h1
  calc γ x * g = (γ x * g * (γ x)⁻¹ * g⁻¹) * (g * γ x) := by group
    _ = 1 * (g * γ x) := by rw [h2]
    _ = g * γ x := one_mul _

/-- Theorem 1 (`thm:connected`): Connected-group non-amenability obstruction dichotomy.
For every connected topological space `G` and either non-amenable Levi obstruction (Case 1
clopen ideal splitting or Case 2 additive slow-dual quotient), a nonzero non-inner derivation
exists (ruling out operator Connes-amenability). -/
theorem thm_1_connected_proved {G : Type} [TopologicalSpace G] [ConnectedSpace G]
    (obs : NonAmenableConnectedObstruction G) :
    match obs with
    | .case1 S =>
        (∀ a₁ ∈ S.A, ∀ a₂ ∈ S.A,
          S.p1 (a₁ * a₂) = a₁ * S.p1 a₂ + S.p1 a₁ * S.p2 a₂) ∧
        ¬ ∃ x : C(G, ℂ), x ∈ S.I ∧ ∀ a ∈ S.A, S.p1 a = a * x - x * S.p2 a
    | .case2 Q =>
        IsBimoduleDerivation (fun a b : Q.Q => a * b) (fun b a : Q.Q => b * a) Q.D ∧
        Q.D ≠ 0 ∧
        ¬ IsInnerBimoduleDerivation (fun a b : Q.Q => a * b) (fun b a : Q.Q => b * a) Q.D := by
  cases obs with
  | case1 S => exact prop_3_3_case1_proved S
  | case2 Q => exact additive_quotient_nonzero_noninner_deriv_proved Q

/-- Non-vacuity witness for `ConnectedIdealSplitting ℝ`. -/
theorem connectedIdealSplitting_nonempty_proved : Nonempty (ConnectedIdealSplitting ℝ) := by
  let I : Submodule ℂ C(ℝ, ℂ) := {
    carrier := {f | f 0 = 0}
    add_mem' := fun {f g} hf hg => by change f 0 + g 0 = 0; rw [hf, hg, add_zero]
    zero_mem' := rfl
    smul_mem' := fun c {f} hf => by change c * f 0 = 0; rw [hf, mul_zero]
  }
  refine ⟨{
    A := ⊤
    I := I
    B := ⊥
    I_sub_A := fun _ _ => trivial
    B_sub_A := fun _ _ => trivial
    mul_in_I := fun a _ f hf => by change a 0 * f 0 = 0; rw [hf, mul_zero]
    inter_eq_zero := fun f hfI hfB => by
      obtain ⟨c, rfl⟩ := Algebra.mem_bot.mp hfB
      have hc : c = 0 := hfI
      subst hc
      exact map_zero _
    I_nontrivial := by
      let f : C(ℝ, ℂ) := ⟨fun r => (r : ℂ), Complex.continuous_ofReal⟩
      refine ⟨f, show f 0 = 0 by simp [f], fun h => ?_⟩
      have h1 : f 1 = (0 : C(ℝ, ℂ)) 1 := congrArg (fun g : C(ℝ, ℂ) => g 1) h
      simp [f] at h1
    p1 := fun f => f - ContinuousMap.const ℝ (f 0)
    p2 := fun f => ContinuousMap.const ℝ (f 0)
    p1_mem := fun f _ => by change f 0 - f 0 = 0; exact sub_self _
    p2_mem := fun f _ => Algebra.mem_bot.mpr ⟨f 0, by ext r; rfl⟩
    decomp := fun f _ => sub_add_cancel f (ContinuousMap.const ℝ (f 0))
    p1_on_I := fun u hu => by
      ext r
      change u r - u 0 = u r
      rw [hu, sub_zero]
    p2_on_I := fun u hu => by
      ext r
      change u 0 = 0
      exact hu
  }⟩

/-- Private dual-number algebra `ℂ[ε]/(ε²)` with discrete topology, witnessing `AdditiveQuotientData`. -/
private structure DualNum where
  re : ℂ
  im : ℂ

private instance : Add DualNum := ⟨fun x y => ⟨x.re + y.re, x.im + y.im⟩⟩
private instance : Zero DualNum := ⟨⟨0, 0⟩⟩
private instance : Neg DualNum := ⟨fun x => ⟨-x.re, -x.im⟩⟩
private instance : Sub DualNum := ⟨fun x y => ⟨x.re - y.re, x.im - y.im⟩⟩
private instance : Mul DualNum := ⟨fun x y => ⟨x.re * y.re, x.re * y.im + x.im * y.re⟩⟩
private instance : One DualNum := ⟨⟨1, 0⟩⟩
private instance : SMul ℂ DualNum := ⟨fun c x => ⟨c * x.re, c * x.im⟩⟩

private lemma DualNum.ext' {x y : DualNum} (hre : x.re = y.re) (him : x.im = y.im) : x = y := by
  cases x; cases y; congr

private instance : CommRing DualNum where
  add := (· + ·)
  zero := 0
  neg := (- ·)
  sub := (· - ·)
  mul := (· * ·)
  one := 1
  nsmul := nsmulRec
  zsmul := zsmulRec
  add_assoc a b c := DualNum.ext' (add_assoc _ _ _) (add_assoc _ _ _)
  zero_add a := DualNum.ext' (zero_add _) (zero_add _)
  add_zero a := DualNum.ext' (add_zero _) (add_zero _)
  neg_add_cancel a := DualNum.ext' (neg_add_cancel _) (neg_add_cancel _)
  add_comm a b := DualNum.ext' (add_comm _ _) (add_comm _ _)
  sub_eq_add_neg a b := DualNum.ext' (sub_eq_add_neg _ _) (sub_eq_add_neg _ _)
  mul_assoc a b c := DualNum.ext' (mul_assoc _ _ _)
    (by change (a.re * b.re) * c.im + (a.re * b.im + a.im * b.re) * c.re =
          a.re * (b.re * c.im + b.im * c.re) + a.im * (b.re * c.re); ring)
  one_mul a := DualNum.ext' (one_mul _) (by change 1 * a.im + 0 * a.re = a.im; ring)
  mul_one a := DualNum.ext' (mul_one _) (by change a.re * 0 + a.im * 1 = a.im; ring)
  left_distrib a b c := DualNum.ext' (left_distrib _ _ _)
    (by change a.re * (b.im + c.im) + a.im * (b.re + c.re) =
          (a.re * b.im + a.im * b.re) + (a.re * c.im + a.im * c.re); ring)
  right_distrib a b c := DualNum.ext' (right_distrib _ _ _)
    (by change (a.re + b.re) * c.im + (a.im + b.im) * c.re =
          (a.re * c.im + a.im * c.re) + (b.re * c.im + b.im * c.re); ring)
  zero_mul a := DualNum.ext' (zero_mul _) (by change 0 * a.im + 0 * a.re = 0; ring)
  mul_zero a := DualNum.ext' (mul_zero _) (by change a.re * 0 + a.im * 0 = 0; ring)
  mul_comm a b := DualNum.ext' (mul_comm _ _)
    (by change a.re * b.im + a.im * b.re = b.re * a.im + b.im * a.re; ring)

private instance : Algebra ℂ DualNum where
  smul := (· • ·)
  algebraMap := {
    toFun := fun c => ⟨c, 0⟩
    map_one' := rfl
    map_mul' := fun a b => DualNum.ext' rfl (by change 0 = a * 0 + 0 * b; ring)
    map_zero' := rfl
    map_add' := fun a b => DualNum.ext' rfl (by change 0 = 0 + 0; ring)
  }
  commutes' _ _ := mul_comm _ _
  smul_def' c x := DualNum.ext' rfl (by change c * x.im = c * x.im + 0 * x.re; ring)

private def dualNumToProd (x : DualNum) : ℂ × ℂ := (x.re, x.im)

private noncomputable instance : TopologicalSpace DualNum :=
  TopologicalSpace.induced dualNumToProd inferInstance

/-- Non-vacuity witness for `AdditiveQuotientData`. -/
theorem additiveQuotientData_nonempty_proved : Nonempty AdditiveQuotientData := by
  have hre : Continuous (fun x : DualNum => x.re) :=
    continuous_fst.comp (continuous_induced_dom (f := dualNumToProd))
  have him : Continuous (fun x : DualNum => x.im) :=
    continuous_snd.comp (continuous_induced_dom (f := dualNumToProd))
  have hT2 : T2Space DualNum := by
    refine ⟨fun x y hxy => ?_⟩
    have hne : dualNumToProd x ≠ dualNumToProd y := fun h =>
      hxy (DualNum.ext' (congrArg Prod.fst h) (congrArg Prod.snd h))
    obtain ⟨u, v, hu, hv, hxu, hyv, huv⟩ := t2_separation hne
    exact ⟨dualNumToProd ⁻¹' u, dualNumToProd ⁻¹' v,
      hu.preimage (continuous_induced_dom (f := dualNumToProd)),
      hv.preimage (continuous_induced_dom (f := dualNumToProd)), hxu, hyv, huv.preimage dualNumToProd⟩
  let V0 : Submodule ℂ DualNum := {
    carrier := {x | x.im = 0}
    add_mem' := fun {x y} hx hy => by change x.im + y.im = 0; rw [hx, hy, add_zero]
    zero_mem' := rfl
    smul_mem' := fun c {x} hx => by change c * x.im = 0; rw [hx, mul_zero]
  }
  let Vhalf : Submodule ℂ DualNum := {
    carrier := {x | x.re = 0}
    add_mem' := fun {x y} hx hy => by change x.re + y.re = 0; rw [hx, hy, add_zero]
    zero_mem' := rfl
    smul_mem' := fun c {x} hx => by change c * x.re = 0; rw [hx, mul_zero]
  }
  let V : ℝ → Submodule ℂ DualNum := fun t =>
    if t = 0 then V0 else if t = 1 / 2 then Vhalf else ⊥
  let D : DualNum →ₗ[ℂ] DualNum := {
    toFun := fun x => ⟨0, ((1 / 2 : ℝ) : ℂ) * x.im⟩
    map_add' := fun x y => DualNum.ext' (by change (0 : ℂ) = 0 + 0; ring)
      (by change ((1 / 2 : ℝ) : ℂ) * (x.im + y.im) =
            ((1 / 2 : ℝ) : ℂ) * x.im + ((1 / 2 : ℝ) : ℂ) * y.im; ring)
    map_smul' := fun c x => DualNum.ext' (by change (0 : ℂ) = c * 0; ring)
      (by change ((1 / 2 : ℝ) : ℂ) * (c * x.im) = c * (((1 / 2 : ℝ) : ℂ) * x.im); ring)
  }
  refine ⟨{
    Q := DualNum
    topQ := inferInstance
    t2Q := hT2
    contAddQ := ⟨continuous_induced_rng.mpr
      (((hre.comp continuous_fst).add (hre.comp continuous_snd)).prodMk
       ((him.comp continuous_fst).add (him.comp continuous_snd)))⟩
    contSmulQ := ⟨continuous_induced_rng.mpr
      ((continuous_fst.mul (hre.comp continuous_snd)).prodMk
       (continuous_fst.mul (him.comp continuous_snd)))⟩
    sep_cont_mul_left := fun a => continuous_induced_rng.mpr
      ((continuous_const.mul hre).prodMk
       ((continuous_const.mul him).add (continuous_const.mul hre)))
    sep_cont_mul_right := fun b => continuous_induced_rng.mpr
      ((hre.mul continuous_const).prodMk
       ((hre.mul continuous_const).add (him.mul continuous_const)))
    δ := 1
    δ_pos := zero_lt_one
    D := D
    D_cont := continuous_induced_rng.mpr (continuous_const.prodMk (continuous_const.mul him))
    V := V
    D_on_V := fun t _ _ u hu => by
      dsimp only [V] at hu
      split_ifs at hu with h0 h1
      · subst h0
        exact DualNum.ext' (by change (0 : ℂ) = 0 * u.re; ring)
          (by change ((1 / 2 : ℝ) : ℂ) * u.im = 0 * u.im; rw [show u.im = 0 from hu]; ring)
      · subst h1
        exact DualNum.ext' (by change (0 : ℂ) = ((1 / 2 : ℝ) : ℂ) * u.re; rw [show u.re = 0 from hu]; ring)
          (by change ((1 / 2 : ℝ) : ℂ) * u.im = ((1 / 2 : ℝ) : ℂ) * u.im; rfl)
      · rw [Submodule.mem_bot] at hu; subst hu; simp
    mul_add_lt := fun t₁ t₂ _ _ _ _ hlt u hu v hv => by
      dsimp only [V] at hu hv ⊢
      split_ifs at hu with h10 h1h <;> split_ifs at hv with h20 h2h
      · subst h10; subst h20; simp [V0]; change u.re * v.im + u.im * v.re = 0; rw [hu, hv]; ring
      · subst h10; subst h2h
        simp [Vhalf]; change u.re * v.re = 0; rw [hv, mul_zero]
      · rw [Submodule.mem_bot] at hv; subst hv; simp
      · subst h1h; subst h20
        simp [Vhalf]; change u.re * v.re = 0; rw [hu, zero_mul]
      · subst h1h; subst h2h; linarith
      · rw [Submodule.mem_bot] at hv; subst hv; simp
      · rw [Submodule.mem_bot] at hu; subst hu; simp
      · rw [Submodule.mem_bot] at hu; subst hu; simp
      · rw [Submodule.mem_bot] at hu; subst hu; simp
    mul_add_ge := fun t₁ t₂ _ _ _ _ hge u hu v hv => by
      dsimp only [V] at hu hv
      split_ifs at hu with h10 h1h <;> split_ifs at hv with h20 h2h
      · subst h10; subst h20; linarith
      · subst h10; subst h2h; linarith
      · rw [Submodule.mem_bot] at hv; subst hv; simp
      · subst h1h; subst h20; linarith
      · subst h1h; subst h2h
        exact DualNum.ext' (by change u.re * v.re = 0; rw [hu, zero_mul])
          (by change u.re * v.im + u.im * v.re = 0; rw [hu, hv]; ring)
      · rw [Submodule.mem_bot] at hv; subst hv; simp
      · rw [Submodule.mem_bot] at hu; subst hu; simp
      · rw [Submodule.mem_bot] at hu; subst hu; simp
      · rw [Submodule.mem_bot] at hu; subst hu; simp
    span_dense := by
      have htop : (⨆ t ∈ Set.Ico (0 : ℝ) 1, V t) = ⊤ := by
        rw [eq_top_iff]
        intro x _
        have hx : x = (⟨x.re, 0⟩ : DualNum) + ⟨0, x.im⟩ :=
          DualNum.ext' (by change x.re = x.re + 0; ring) (by change x.im = 0 + x.im; ring)
        rw [hx]
        refine Submodule.add_mem _ ?_ ?_
        · exact Submodule.mem_iSup_of_mem (0 : ℝ)
            (Submodule.mem_iSup_of_mem ⟨le_rfl, zero_lt_one⟩ (by simp [V, V0]))
        · exact Submodule.mem_iSup_of_mem (1 / 2 : ℝ)
            (Submodule.mem_iSup_of_mem ⟨by norm_num, by norm_num⟩ (by simp [V, Vhalf]))
      rw [htop]
      exact dense_univ
    nontrivial_pos := by
      refine ⟨1 / 2, by norm_num, by norm_num, ⟨0, 1⟩, ?_, fun h => ?_⟩
      · simp [V, Vhalf]
      · have h1 : (1 : ℂ) = 0 := congrArg DualNum.im h
        exact one_ne_zero h1
  }⟩
