/-
Copyright (c) 2026 Dave Goel.
Licensed under the Apache License, Version 2.0. See LICENSE and NOTICE.
-/
module

public import Mathlib.Algebra.Lie.Ideal
public import Mathlib.Algebra.Lie.Nilpotent
public import Mathlib.Algebra.Lie.Prod
public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
public import Mathlib.Topology.Algebra.Group.Basic
public import Mathlib.Topology.Compactness.Compact
public import Rsw084.Defs.Derivations

/-!
# Proofs for Lemmas 3.1, 3.2, B.1, and Proposition 4.4 (`lem:levi-lift`, `lem:mautner`, `lem:n1`, `prop:spectral-gap`)
-/

@[expose] public section

namespace Rsw084

open scoped BigOperators

/-- Lemma 3.1 (`lem:levi-lift`). -/
theorem lem_3_1_levi_lift_proved :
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
      (∀ (x : S) (k : ∀ i, G i), (∀ i, p i (k i) = 1) → ∀ i, γ i x * k i = k i * γ i x)) := by
  refine ⟨?_, ?_⟩
  · intro R k s _ _ _ _ _ hzero σ h2 x
    let φ : s →ₗ⁅R⁆ k :=
      { toFun := fun y => (σ y).1
        map_add' := fun y₁ y₂ => by simp
        map_smul' := fun c y => by simp
        map_lie' := fun {y₁ y₂} => by simp }
    have hφ0 : φ = 0 := hzero φ
    have h1 : (σ x).1 = 0 := by
      have := congrArg (fun f : s →ₗ⁅R⁆ k => f x) hφ0
      simpa [φ] using this
    exact Prod.ext h1 (h2 x)
  · intro I _ G _ L S _ _ π p hp γL γ hγ_lift hγ_uniq hγ_cent
    refine ⟨?_, ?_⟩
    · intro i j h x
      have hcomp : (π h).comp (γ j) = γ i := by
        apply hγ_uniq i ((π h).comp (γ j))
        intro y
        simp only [MonoidHom.comp_apply, hp h, hγ_lift j]
      exact congrArg (fun f : S →* G i => f x) hcomp
    · intro x k hk i
      exact hγ_cent i x (k i) (hk i)

/-- Lemma 3.2 (`lem:mautner`). -/
theorem lem_3_2_mautner_proved :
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
      (⋂ i, {g : G | ∃ m ∈ M, ∃ k ∈ K i, g = m * k}) = M) := by
  refine ⟨?_, ?_, ?_⟩
  · intro G H _ _ _ _ _ π hcont S v hfix
    refine ⟨isClosed_eq (hcont v) continuous_const, ?_⟩
    intro x ι F _ s hs htend
    have hnorm_eq : ∀ i, ‖π x v - v‖ = ‖π (s i * x * (s i)⁻¹) v - v‖ := by
      intro i
      have hsi : π (s i) v = v := hfix (s i) (hs i)
      have hsi_inv : π (s i)⁻¹ v = v := by
        apply (π (s i)).injective
        calc π (s i) (π (s i)⁻¹ v) = (π (s i) * π (s i)⁻¹) v := rfl
          _ = π (s i * (s i)⁻¹) v := by rw [← map_mul]
          _ = π 1 v := by rw [mul_inv_cancel]
          _ = v := by rw [map_one]; rfl
          _ = π (s i) v := hsi.symm
      have hmap : π (s i) (π x v - v) = π (s i * x * (s i)⁻¹) v - v := by
        rw [map_sub, hsi]
        congr 1
        calc π (s i) (π x v) = π (s i) (π x (π (s i)⁻¹ v)) := by rw [hsi_inv]
          _ = (π (s i) * π x * π (s i)⁻¹) v := rfl
          _ = π (s i * x * (s i)⁻¹) v := by rw [← map_mul, ← map_mul]
      rw [← (π (s i)).norm_map (π x v - v), hmap]
    have hlim0 : Filter.Tendsto (fun i => ‖π (s i * x * (s i)⁻¹) v - v‖) F (nhds 0) := by
      have h1 : Filter.Tendsto (fun i => π (s i * x * (s i)⁻¹) v) F (nhds (π 1 v)) :=
        (hcont v).continuousAt.tendsto.comp htend
      have h1' : Filter.Tendsto (fun i => π (s i * x * (s i)⁻¹) v) F (nhds v) := by
        simpa [map_one] using h1
      have hsub : Filter.Tendsto (fun i => π (s i * x * (s i)⁻¹) v - v) F (nhds (v - v)) :=
        h1'.sub (tendsto_const_nhds (x := v))
      have h2 := hsub.norm
      simpa using h2
    have hconst : Filter.Tendsto (fun _ : ι => ‖π x v - v‖) F (nhds 0) := by
      have hfun : (fun _ : ι => ‖π x v - v‖) = (fun i => ‖π (s i * x * (s i)⁻¹) v - v‖) :=
        funext hnorm_eq
      rw [hfun]
      exact hlim0
    have hzero : ‖π x v - v‖ = 0 := tendsto_nhds_unique tendsto_const_nhds hconst
    exact sub_eq_zero.mp (norm_eq_zero.mp hzero)
  · intro R L _ _ _ r s₁ s' hdecomp hr_decomp hcomm
    dsimp only
    set br : Submodule R L := lieBracketSpan R L (s₁ : Set L) (r : Set L)
    set n : LieSubalgebra R L := LieSubalgebra.lieSpan R L ((s₁ : Set L) ∪ (br : Set L))
    have hs₁_sub : ∀ b ∈ s₁, b ∈ n := fun b hb =>
      LieSubalgebra.subset_lieSpan (Or.inl hb)
    have hbr_sub : ∀ z ∈ br, z ∈ n := fun z hz =>
      LieSubalgebra.subset_lieSpan (Or.inr hz)
    have hbr_gen : ∀ b ∈ s₁, ∀ a ∈ r, ⁅b, a⁆ ∈ br := fun b hb a ha =>
      Submodule.subset_span ⟨b, hb, a, ha, rfl⟩
    have hgen_ideal : ∀ y ∈ (s₁ : Set L) ∪ (br : Set L), ∀ x : L, ⁅x, y⁆ ∈ n := by
      intro y hy x
      rcases hdecomp x with ⟨a, ha, b, hb, c, hc, rfl⟩
      rw [add_lie, add_lie]
      rcases hy with hy | hy
      · have h1 : ⁅a, y⁆ ∈ n := by
          rw [← lie_skew a y]
          exact n.neg_mem (hbr_sub _ (hbr_gen y hy a ha))
        have h2 : ⁅b, y⁆ ∈ n := hs₁_sub _ (s₁.lie_mem hb hy)
        have h3 : ⁅c, y⁆ ∈ n := by rw [hcomm y hy c hc]; exact n.zero_mem
        exact n.add_mem (n.add_mem h1 h2) h3
      · refine Submodule.span_induction (p := fun y _ => ⁅a, y⁆ + ⁅b, y⁆ + ⁅c, y⁆ ∈ n) ?_ ?_ ?_ ?_ hy
        · rintro _ ⟨b₀, hb₀, a₀', ha₀', rfl⟩
          rcases hr_decomp a ha with ⟨a₀, _ha₀, aPlus, haPlus, ha₀_cent, rfl⟩
          have ha1 : ⁅a₀, ⁅b₀, a₀'⁆⁆ ∈ n := by
            rw [leibniz_lie]
            have h0 : ⁅a₀, b₀⁆ = 0 := by rw [← lie_skew a₀ b₀, ha₀_cent b₀ hb₀, neg_zero]
            rw [h0, zero_lie, zero_add]
            exact hbr_sub _ (hbr_gen b₀ hb₀ _ (r.lie_mem ha₀'))
          have ha2 : ⁅aPlus, ⁅b₀, a₀'⁆⁆ ∈ n :=
            n.lie_mem (hbr_sub _ haPlus) (hbr_sub _ (hbr_gen b₀ hb₀ a₀' ha₀'))
          have ha_all : ⁅a₀ + aPlus, ⁅b₀, a₀'⁆⁆ ∈ n := by
            rw [add_lie]; exact n.add_mem ha1 ha2
          have hb_all : ⁅b, ⁅b₀, a₀'⁆⁆ ∈ n :=
            hbr_sub _ (hbr_gen b hb _ (r.lie_mem ha₀'))
          have hc_all : ⁅c, ⁅b₀, a₀'⁆⁆ ∈ n := by
            rw [leibniz_lie, hcomm b₀ hb₀ c hc, zero_lie, zero_add]
            exact hbr_sub _ (hbr_gen b₀ hb₀ _ (r.lie_mem ha₀'))
          exact n.add_mem (n.add_mem ha_all hb_all) hc_all
        · simp [n.zero_mem]
        · intro u v _ _ hu hv
          have heq : ⁅a, u + v⁆ + ⁅b, u + v⁆ + ⁅c, u + v⁆ =
              (⁅a, u⁆ + ⁅b, u⁆ + ⁅c, u⁆) + (⁅a, v⁆ + ⁅b, v⁆ + ⁅c, v⁆) := by
            simp only [lie_add]; abel
          rw [heq]
          exact n.add_mem hu hv
        · intro t u _ hu
          have heq : ⁅a, t • u⁆ + ⁅b, t • u⁆ + ⁅c, t • u⁆ = t • (⁅a, u⁆ + ⁅b, u⁆ + ⁅c, u⁆) := by
            simp only [lie_smul, smul_add]
          rw [heq]
          exact n.smul_mem t hu
    let J : LieSubalgebra R L :=
      { carrier := {y : L | y ∈ n ∧ ∀ z : L, ⁅z, y⁆ ∈ n}
        add_mem' := fun {u v} hu hv =>
          ⟨n.add_mem hu.1 hv.1, fun z => by rw [lie_add]; exact n.add_mem (hu.2 z) (hv.2 z)⟩
        zero_mem' := ⟨n.zero_mem, fun z => by simp [n.zero_mem]⟩
        smul_mem' := fun t {u} hu =>
          ⟨n.smul_mem t hu.1, fun z => by rw [lie_smul]; exact n.smul_mem t (hu.2 z)⟩
        lie_mem' := fun {u v} hu hv =>
          ⟨n.lie_mem hu.1 hv.1, fun z => by
            rw [leibniz_lie]
            exact n.add_mem (n.lie_mem (hu.2 z) hv.1) (n.lie_mem hu.1 (hv.2 z))⟩ }
    have hn_le_J : n ≤ J := by
      refine LieSubalgebra.lieSpan_le.mpr ?_
      intro y hy
      exact ⟨LieSubalgebra.subset_lieSpan hy, hgen_ideal y hy⟩
    intro x y hy
    exact (hn_le_J hy).2 x
  · intro G I _ _ _ _ _ M hM K hK_comp hK_one hK_dir hK_inter
    ext g
    simp only [Set.mem_iInter, Set.mem_ofPred_eq]
    constructor
    · intro hg
      let F : I → Set G := fun i => K i ∩ (fun k => g * k⁻¹) ⁻¹' M
      have hF_closed : ∀ i, IsClosed (F i) := fun i =>
        (hK_comp i).isClosed.inter (hM.preimage (continuous_const.mul continuous_inv))
      have hF_comp : ∀ i, IsCompact (F i) := fun i =>
        (hK_comp i).of_isClosed_subset (hF_closed i) Set.inter_subset_left
      have hF_ne : ∀ i, (F i).Nonempty := by
        intro i
        rcases hg i with ⟨m, hm, k, hk, hmk⟩
        refine ⟨k, hk, ?_⟩
        show g * k⁻¹ ∈ M
        rw [hmk, mul_inv_cancel_right]
        exact hm
      have hF_dir : Directed (· ⊇ ·) F := by
        intro i j
        rcases hK_dir i j with ⟨l, hl⟩
        refine ⟨l, ?_, ?_⟩
        · intro k hk
          exact ⟨(hl hk.1).1, hk.2⟩
        · intro k hk
          exact ⟨(hl hk.1).2, hk.2⟩
      obtain ⟨k, hk⟩ :=
        IsCompact.nonempty_iInter_of_directed_nonempty_isCompact_isClosed F hF_dir hF_ne hF_comp hF_closed
      have hk1 : k = 1 := by
        have hkK : k ∈ ⋂ i, K i := Set.mem_iInter.mpr (fun i => (Set.mem_iInter.mp hk i).1)
        rw [hK_inter] at hkK
        exact hkK
      have i0 : I := Classical.arbitrary I
      have hgM : g * k⁻¹ ∈ M := (Set.mem_iInter.mp hk i0).2
      simpa [hk1] using hgM
    · intro hg i
      exact ⟨g, hg, 1, hK_one i, (mul_one g).symm⟩

/-- Lemma B.1 (`lem:n1`). -/
theorem lem_b_1_n1_proved {R L : Type} [CommRing R] [LieRing L] [LieAlgebra R L]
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
      (∀ x ∈ s₁, ∀ u ∈ n₁, ⁅x, u⁆ = 0) → n₁ = ⊥) := by
  dsimp only
  set br : Submodule R L := lieBracketSpan R L (s₁ : Set L) (r : Set L)
  set n₁ : LieIdeal R L := LieSubmodule.lieSpan R L (br : Set L)
  set Jsub : Submodule R L :=
    lieBracketSpan R L (s₁ : Set L) (n₁ : Set L) ⊔ lieBracketSpan R L (n₁ : Set L) (n₁ : Set L)
  have hbr_le_n₁ : (br : Set L) ⊆ (n₁ : Set L) := LieSubmodule.subset_lieSpan
  have hJ_le_n₁ : (Jsub : Set L) ⊆ (n₁ : Set L) := by
    intro y hy
    change y ∈ Jsub at hy
    rw [Submodule.mem_sup] at hy
    rcases hy with ⟨y₁, hy₁, y₂, hy₂, rfl⟩
    have h1 : y₁ ∈ n₁ := by
      refine Submodule.span_induction ?_ n₁.zero_mem (fun _ _ _ _ h1 h2 => n₁.add_mem h1 h2)
        (fun c _ _ h => n₁.smul_mem c h) hy₁
      rintro _ ⟨x, -, u, hu, rfl⟩
      exact n₁.lie_mem hu
    have h2 : y₂ ∈ n₁ := by
      refine Submodule.span_induction ?_ n₁.zero_mem (fun _ _ _ _ h1 h2 => n₁.add_mem h1 h2)
        (fun c _ _ h => n₁.smul_mem c h) hy₂
      rintro _ ⟨u₁, -, u₂, hu₂, rfl⟩
      exact n₁.lie_mem hu₂
    exact n₁.add_mem h1 h2
  have hJ_lie : ∀ x : L, ∀ y ∈ Jsub, ⁅x, y⁆ ∈ Jsub := by
    intro x y hy
    rcases hL x with ⟨a, ha, b, hb, rfl⟩
    rw [Submodule.mem_sup] at hy
    rcases hy with ⟨y₁, hy₁, y₂, hy₂, rfl⟩
    rw [lie_add]
    refine Jsub.add_mem ?_ ?_
    · refine Submodule.span_induction ?_ (by simp)
        (fun u v _ _ hu hv => by rw [lie_add]; exact Jsub.add_mem hu hv)
        (fun c u _ hu => by rw [lie_smul]; exact Jsub.smul_mem c hu) hy₁
      rintro _ ⟨x₀, hx₀, u, hu, rfl⟩
      rw [add_lie]
      refine Jsub.add_mem ?_ ?_
      · rw [leibniz_lie]
        have h1 : ⁅⁅a, x₀⁆, u⁆ ∈ lieBracketSpan R L (n₁ : Set L) (n₁ : Set L) := by
          have hax : ⁅a, x₀⁆ ∈ n₁ := by
            rw [← lie_skew a x₀]
            exact n₁.neg_mem (hbr_le_n₁ (Submodule.subset_span ⟨x₀, hx₀, a, ha, rfl⟩))
          exact Submodule.subset_span ⟨⁅a, x₀⁆, hax, u, hu, rfl⟩
        have h2 : ⁅x₀, ⁅a, u⁆⁆ ∈ lieBracketSpan R L (s₁ : Set L) (n₁ : Set L) :=
          Submodule.subset_span ⟨x₀, hx₀, ⁅a, u⁆, n₁.lie_mem hu, rfl⟩
        exact Jsub.add_mem (Submodule.mem_sup_right h1) (Submodule.mem_sup_left h2)
      · rw [leibniz_lie]
        have h1 : ⁅⁅b, x₀⁆, u⁆ ∈ lieBracketSpan R L (s₁ : Set L) (n₁ : Set L) :=
          Submodule.subset_span ⟨⁅b, x₀⁆, hs₁_ideal b hb x₀ hx₀, u, hu, rfl⟩
        have h2 : ⁅x₀, ⁅b, u⁆⁆ ∈ lieBracketSpan R L (s₁ : Set L) (n₁ : Set L) :=
          Submodule.subset_span ⟨x₀, hx₀, ⁅b, u⁆, n₁.lie_mem hu, rfl⟩
        exact Jsub.add_mem (Submodule.mem_sup_left h1) (Submodule.mem_sup_left h2)
    · refine Submodule.span_induction ?_ (by simp)
        (fun u v _ _ hu hv => by rw [lie_add]; exact Jsub.add_mem hu hv)
        (fun c u _ hu => by rw [lie_smul]; exact Jsub.smul_mem c hu) hy₂
      rintro _ ⟨u₁, hu₁, u₂, hu₂, rfl⟩
      rw [leibniz_lie]
      have h1 : ⁅⁅a + b, u₁⁆, u₂⁆ ∈ lieBracketSpan R L (n₁ : Set L) (n₁ : Set L) :=
        Submodule.subset_span ⟨⁅a + b, u₁⁆, n₁.lie_mem hu₁, u₂, hu₂, rfl⟩
      have h2 : ⁅u₁, ⁅a + b, u₂⁆⁆ ∈ lieBracketSpan R L (n₁ : Set L) (n₁ : Set L) :=
        Submodule.subset_span ⟨u₁, hu₁, ⁅a + b, u₂⁆, n₁.lie_mem hu₂, rfl⟩
      exact Jsub.add_mem (Submodule.mem_sup_right h1) (Submodule.mem_sup_right h2)
  let J : LieIdeal R L :=
    { toSubmodule := Jsub
      lie_mem := fun {x y} hy => hJ_lie x y hy }
  have hbr_le_J : (br : Set L) ⊆ (J : Set L) := by
    intro y hy
    refine Submodule.span_induction ?_ J.zero_mem (fun _ _ _ _ h1 h2 => J.add_mem h1 h2)
      (fun c _ _ h => J.smul_mem c h) hy
    rintro _ ⟨x, hx, a, ha, rfl⟩
    have hmem := hs₁_idem x hx a ha
    have hmono : lieBracketSpan R L (s₁ : Set L) (br : Set L) ≤
        lieBracketSpan R L (s₁ : Set L) (n₁ : Set L) := by
      refine Submodule.span_mono ?_
      rintro _ ⟨x', hx', u, hu, rfl⟩
      exact ⟨x', hx', u, hbr_le_n₁ hu, rfl⟩
    exact Submodule.mem_sup_left (hmono hmem)
  have hn₁_le_J : n₁ ≤ J := LieSubmodule.lieSpan_le.mpr hbr_le_J
  have heq : (n₁ : Set L) = (Jsub : Set L) :=
    Set.Subset.antisymm (fun y hy => hn₁_le_J hy) hJ_le_n₁
  refine ⟨heq, ?_, ?_⟩
  · intro N hN
    refine LieSubmodule.lieSpan_le.mpr ?_
    intro y hy
    refine Submodule.span_induction ?_ N.zero_mem (fun _ _ _ _ h1 h2 => N.add_mem h1 h2)
      (fun c _ _ h => N.smul_mem c h) hy
    rintro _ ⟨x, -, a, ha, rfl⟩
    exact hN x a ha
  · intro hnilp htriv
    have hs₁_bot : lieBracketSpan R L (s₁ : Set L) (n₁ : Set L) = ⊥ := by
      rw [Submodule.eq_bot_iff]
      intro y hy
      refine Submodule.span_induction ?_ rfl (fun _ _ _ _ h1 h2 => by simp [h1, h2])
        (fun c _ _ h => by simp [h]) hy
      rintro _ ⟨x, hx, u, hu, rfl⟩
      exact htriv x hx u hu
    let T : LieIdeal R n₁ := ⁅(⊤ : LieIdeal R n₁), (⊤ : LieIdeal R n₁)⁆
    have hself : ∀ u : n₁, u ∈ T := by
      intro u
      have huJ : (u : L) ∈ Jsub := by
        have hmem : (u : L) ∈ (n₁ : Set L) := u.2
        rw [heq] at hmem
        exact hmem
      rw [show Jsub = lieBracketSpan R L (n₁ : Set L) (n₁ : Set L) by simp [Jsub, hs₁_bot]] at huJ
      have hspan : ∀ y ∈ lieBracketSpan R L (n₁ : Set L) (n₁ : Set L),
          ∃ w : n₁, (w : L) = y ∧ w ∈ T := by
        intro y hy
        refine Submodule.span_induction ?_ ⟨0, rfl, T.zero_mem⟩ ?_ ?_ hy
        · rintro _ ⟨a, ha, b, hb, rfl⟩
          refine ⟨⁅(⟨a, ha⟩ : n₁), (⟨b, hb⟩ : n₁)⁆, rfl, ?_⟩
          exact LieSubmodule.lie_mem_lie trivial trivial
        · rintro _ _ _ _ ⟨w₁, rfl, hw₁⟩ ⟨w₂, rfl, hw₂⟩
          exact ⟨w₁ + w₂, rfl, T.add_mem hw₁ hw₂⟩
        · rintro c _ _ ⟨w, rfl, hw⟩
          exact ⟨c • w, rfl, T.smul_mem c hw⟩
      rcases hspan (u : L) huJ with ⟨w, hw_eq, hw_mem⟩
      have : w = u := Subtype.ext hw_eq
      rwa [← this]
    have hlcs : ∀ m : ℕ, LieModule.lowerCentralSeries R n₁ n₁ m = ⊤ := by
      intro m
      induction m with
      | zero => exact LieModule.lowerCentralSeries_zero R n₁ n₁
      | succ m ih =>
        rw [LieModule.lowerCentralSeries_succ, ih, eq_top_iff]
        intro u _
        exact hself u
    rcases (LieModule.isNilpotent_iff (R := R) (L := n₁) (M := n₁)).mp hnilp with ⟨m, hm⟩
    rw [hlcs m] at hm
    rw [eq_bot_iff]
    intro x hx
    have h0 : (⟨x, hx⟩ : n₁) = 0 := by
      have : (⟨x, hx⟩ : n₁) ∈ (⊥ : LieSubmodule R n₁ n₁) := hm ▸ trivial
      simpa using this
    exact congrArg Subtype.val h0

/-- Proposition 4.4 (`prop:spectral-gap`). -/
theorem prop_4_4_spectral_gap_proved :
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
      2 * ρ < 2 * ((k : ℝ) / (k₀ : ℝ)) * ρ) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro R L _ _ _ m s₁ hnilp hne hgen hz1_triv
    have hmem_gen : ∀ y ∈ m, y ∈ lieBracketSpan R L (s₁ : Set L) (m : Set L) ⊔
        lieBracketSpan R L (m : Set L) (m : Set L) := by
      intro y hy
      have h1 : y ∈ (m : Set L) := hy
      rw [hgen] at h1
      exact h1
    by_contra hnone
    push Not at hnone
    have hz1_ne_top : lieCenter1 R m ≠ ⊤ := by
      intro htop
      apply hne
      rw [eq_bot_iff]
      intro y hy
      have hy_gen := hmem_gen y hy
      rw [Submodule.mem_sup] at hy_gen
      rcases hy_gen with ⟨y₁, hy₁, y₂, hy₂, rfl⟩
      have h1 : y₁ = 0 := by
        refine Submodule.span_induction ?_ rfl (fun _ _ _ _ a b => by simp [a, b])
          (fun c _ _ a => by simp [a]) hy₁
        rintro _ ⟨x, hx, u, hu, rfl⟩
        exact hz1_triv x hx ⟨u, hu⟩ (htop.symm ▸ trivial)
      have h2 : y₂ = 0 := by
        refine Submodule.span_induction ?_ rfl (fun _ _ _ _ a b => by simp [a, b])
          (fun c _ _ a => by simp [a]) hy₂
        rintro _ ⟨u₁, hu₁, u₂, hu₂, rfl⟩
        have hmem : (⟨u₁, hu₁⟩ : m) ∈ lieCenter1 R m := htop.symm ▸ trivial
        have h0 : ⁅(⟨u₁, hu₁⟩ : m), (⟨u₂, hu₂⟩ : m)⁆ = 0 :=
          ((LieModule.mem_ker (R := R) (L := m) (M := m) ⟨u₁, hu₁⟩).mp hmem) ⟨u₂, hu₂⟩
        exact congrArg Subtype.val h0
      simp [h1, h2]
    rcases (LieModule.isNilpotent_iff (R := R) (L := m) (M := m)).mp hnilp with ⟨K, hK⟩
    have hex : ∃ n : ℕ, LieModule.lowerCentralSeries R m m n ≤ lieCenter1 R m :=
      ⟨K, hK ▸ bot_le⟩
    classical
    let n0 : ℕ := Nat.find hex
    have hn0_le : LieModule.lowerCentralSeries R m m n0 ≤ lieCenter1 R m := Nat.find_spec hex
    have hn0_pos : 0 < n0 := by
      by_contra h0
      have h0' : n0 = 0 := Nat.eq_zero_of_not_pos h0
      rw [h0', LieModule.lowerCentralSeries_zero] at hn0_le
      exact hz1_ne_top (top_unique hn0_le)
    obtain ⟨n', hn'⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hn0_pos)
    have hn'_not : ¬ (LieModule.lowerCentralSeries R m m n' ≤ lieCenter1 R m) :=
      Nat.find_min hex (by omega)
    rw [IsConcreteLE.not_le_iff_exists] at hn'_not
    rcases hn'_not with ⟨z₀, hz₀_mem, hz₀_not_z1⟩
    have hz₀_z2 : z₀ ∈ lieCenter2 R m := by
      intro y
      have hmem : ⁅y, z₀⁆ ∈ LieModule.lowerCentralSeries R m m (n' + 1) := by
        rw [LieModule.lowerCentralSeries_succ]
        exact LieSubmodule.lie_mem_lie trivial hz₀_mem
      have hmem' : ⁅y, z₀⁆ ∈ lieCenter1 R m := hn0_le (hn'.symm ▸ hmem)
      rw [← lie_skew z₀ y]
      exact (lieCenter1 R m).neg_mem hmem'
    have hz₀_comm_s1 : ∀ x ∈ s₁, ⁅x, (z₀ : L)⁆ = 0 := fun x hx => hnone x hx z₀ hz₀_z2
    apply hz₀_not_z1
    unfold lieCenter1
    rw [LieModule.mem_ker]
    intro y
    apply Subtype.ext
    change ⁅(z₀ : L), (y : L)⁆ = 0
    have hy_gen := hmem_gen (y : L) y.2
    rw [Submodule.mem_sup] at hy_gen
    rcases hy_gen with ⟨y₁, hy₁, y₂, hy₂, hy_eq⟩
    rw [← hy_eq, lie_add]
    have h1 : ⁅(z₀ : L), y₁⁆ = 0 := by
      refine Submodule.span_induction ?_ (by simp)
        (fun u v _ _ hu hv => by rw [lie_add, hu, hv, add_zero])
        (fun c u _ hu => by rw [lie_smul, hu, smul_zero]) hy₁
      rintro _ ⟨x, hx, u, hu, rfl⟩
      rw [leibniz_lie]
      have ha : ⁅(z₀ : L), x⁆ = 0 := by rw [← lie_skew (z₀ : L) x, hz₀_comm_s1 x hx, neg_zero]
      have hb : ⁅x, ⁅(z₀ : L), u⁆⁆ = 0 :=
        hz1_triv x hx ⁅z₀, ⟨u, hu⟩⁆ (hz₀_z2 ⟨u, hu⟩)
      rw [ha, zero_lie, hb, add_zero]
    have h2 : ⁅(z₀ : L), y₂⁆ = 0 := by
      refine Submodule.span_induction ?_ (by simp)
        (fun u v _ _ hu hv => by rw [lie_add, hu, hv, add_zero])
        (fun c u _ hu => by rw [lie_smul, hu, smul_zero]) hy₂
      rintro _ ⟨u₁, hu₁, u₂, hu₂, rfl⟩
      rw [leibniz_lie]
      have ha : ⁅⁅(z₀ : L), u₁⁆, u₂⁆ = 0 := by
        have hmem := hz₀_z2 ⟨u₁, hu₁⟩
        have h0 := ((LieModule.mem_ker (R := R) (L := m) (M := m) ⁅z₀, ⟨u₁, hu₁⟩⁆).mp hmem) ⟨u₂, hu₂⟩
        exact congrArg Subtype.val h0
      have hb : ⁅u₁, ⁅(z₀ : L), u₂⁆⁆ = 0 := by
        have hmem := hz₀_z2 ⟨u₂, hu₂⟩
        have h0 := ((LieModule.mem_ker (R := R) (L := m) (M := m) ⁅z₀, ⟨u₂, hu₂⟩⁆).mp hmem) ⟨u₁, hu₁⟩
        rw [← lie_skew u₁ ⁅(z₀ : L), u₂⁆]
        exact neg_eq_zero.mpr (congrArg Subtype.val h0)
      rw [ha, hb, add_zero]
    rw [h1, h2, add_zero]
  · intro d
    have hsum : weilWeightSumOdd d = (d : ℝ) ^ 2 / 2 := by
      induction d with
      | zero => simp [weilWeightSumOdd]
      | succ n ih =>
        unfold weilWeightSumOdd at ih ⊢
        rw [Finset.sum_range_succ, ih]
        push_cast
        ring
    refine ⟨hsum, ?_⟩
    intro hd
    rw [hsum]
    have hdR : (1 : ℝ) ≤ (d : ℝ) := Nat.one_le_cast.mpr hd
    nlinarith
  · intro e
    have hsum : weilWeightSumDual e = (e : ℝ) * ((e : ℝ) + 1) / 2 := by
      induction e with
      | zero => simp [weilWeightSumDual]
      | succ n ih =>
        unfold weilWeightSumDual at ih ⊢
        rw [Finset.sum_range_succ, ih]
        push_cast
        ring
    refine ⟨hsum, ?_⟩
    intro he
    rw [hsum]
    have heR : (1 : ℝ) ≤ (e : ℝ) := Nat.one_le_cast.mpr he
    nlinarith
  · intro P h0 hstep d
    refine Nat.strongRecOn d ?_
    intro n ih
    rcases Nat.eq_zero_or_pos n with rfl | hpos
    · exact h0
    · exact hstep n hpos ih
  · intro k k₀ ρ hk₀ hk hρ
    have hk₀R : (0 : ℝ) < (k₀ : ℝ) := Nat.cast_pos.mpr hk₀
    have hkR : (k₀ : ℝ) + 1 ≤ (k : ℝ) := by exact_mod_cast hk
    have hgt : (1 : ℝ) < (k : ℝ) / (k₀ : ℝ) := by
      rw [one_lt_div hk₀R]
      linarith
    nlinarith

end Rsw084
