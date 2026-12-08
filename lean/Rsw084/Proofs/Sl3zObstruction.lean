/-
Copyright (c) 2026 Dave Goel.
Licensed under the Apache License, Version 2.0. See LICENSE and NOTICE.
-/
module

public import Mathlib.Data.Finset.Basic
public import Mathlib.Data.Nat.Factorial.Basic
public import Mathlib.Data.ZMod.Basic
public import Mathlib.LinearAlgebra.Matrix.SpecialLinearGroup
public import Mathlib.Topology.Order.Basic
public import Rsw084.Defs.DiscreteCsw

/-!
# Proofs for Proposition 4 (`prop:sl3z`): `SL(3, ℤ)` Congruence Subgroups and `K_fd` Obstruction
-/

@[expose] public section

namespace Rsw084

/-- Divisibility antitonicity of principal congruence subgroups of `SL(3, ℤ)`:
`ℓ₁ ∣ ℓ₂ → Γ(ℓ₂) ≤ Γ(ℓ₁)`. -/
theorem sl3ZCongruence_anti_dvd_proved {ℓ₁ ℓ₂ : ℕ} (h : ℓ₁ ∣ ℓ₂) :
    sl3ZCongruence ℓ₂ ≤ sl3ZCongruence ℓ₁ := by
  intro g hg
  simp only [sl3ZCongruence, MonoidHom.mem_ker] at hg ⊢
  have hcast : ∀ z : ℤ, ZMod.castHom h (ZMod ℓ₁) (z : ZMod ℓ₂) = (z : ZMod ℓ₁) := fun z => by
    simp
  have hmap : Matrix.SpecialLinearGroup.map (ZMod.castHom h (ZMod ℓ₁))
      (Matrix.SpecialLinearGroup.map (Int.castRingHom (ZMod ℓ₂)) g) =
      Matrix.SpecialLinearGroup.map (Int.castRingHom (ZMod ℓ₁)) g := by
    ext i j
    exact hcast (g.1 i j)
  rw [← hmap, hg, map_one]

/-- Finite-intersection lcm cofinality on `(ℕ₊, ∣)`: for any finite set of positive congruence
levels `L`, there exists `ℓ₀ > 0` such that `Γ(ℓ) ≤ Γ(m)` for all `m ∈ L` whenever `ℓ₀ ∣ ℓ`. -/
theorem sl3ZCongruence_lcm_cofinal_proved (L : Finset ℕ) (hpos : ∀ m ∈ L, 0 < m) :
    ∃ ℓ₀ : ℕ, 0 < ℓ₀ ∧ ∀ ℓ : ℕ, ℓ₀ ∣ ℓ → ∀ m ∈ L, sl3ZCongruence ℓ ≤ sl3ZCongruence m := by
  have hL : ∃ ℓ₀ : ℕ, 0 < ℓ₀ ∧ ∀ m ∈ L, m ∣ ℓ₀ := by
    classical
    induction L using Finset.induction with
    | empty =>
      exact ⟨1, Nat.one_pos, fun m hm => absurd hm (Finset.notMem_empty m)⟩
    | insert a s _ ih =>
      obtain ⟨ℓs, hℓs_pos, hℓs_dvd⟩ := ih (fun m hm => hpos m (Finset.mem_insert_of_mem hm))
      have ha_pos : 0 < a := hpos a (Finset.mem_insert_self a s)
      refine ⟨Nat.lcm a ℓs, Nat.lcm_pos ha_pos hℓs_pos, fun m hm => ?_⟩
      rcases Finset.mem_insert.mp hm with rfl | hms
      · exact Nat.dvd_lcm_left m ℓs
      · exact dvd_trans (hℓs_dvd m hms) (Nat.dvd_lcm_right a ℓs)
  obtain ⟨ℓ₀, hℓ₀_pos, hℓ₀_dvd⟩ := hL
  exact ⟨ℓ₀, hℓ₀_pos, fun ℓ hℓ m hm => sl3ZCongruence_anti_dvd_proved (dvd_trans (hℓ₀_dvd m hm) hℓ)⟩

/-- Exact coset-constant commutation `u · d_ℓ = d_ℓ · u` on `SL(3, ℤ) × SL(3, ℤ)` whenever `u`
factors through `SL(3, ℤ)/Γ(ℓ₀)` and `ℓ₀ ∣ ℓ`, together with diagonal normalization `d_ℓ(g, g) = 1`. -/
theorem sl3ZCongruenceDiag_commute_proved (ℓ₀ ℓ : ℕ) (hdvd : ℓ₀ ∣ ℓ)
    (u : SL3Z → ℂ) (hu : FactorsThroughCongruence ℓ₀ u) :
    (∀ g : SL3Z, sl3ZCongruenceDiag ℓ g g = 1) ∧
    (∀ g h : SL3Z, u g * sl3ZCongruenceDiag ℓ g h = sl3ZCongruenceDiag ℓ g h * u h) := by
  constructor
  · intro g
    unfold sl3ZCongruenceDiag
    rw [inv_mul_cancel, ite_eq_left (sl3ZCongruence ℓ).one_mem]
  · intro g h
    unfold sl3ZCongruenceDiag
    by_cases hmem : g⁻¹ * h ∈ sl3ZCongruence ℓ
    · rw [ite_eq_left hmem]
      have h0 : g⁻¹ * h ∈ sl3ZCongruence ℓ₀ := sl3ZCongruence_anti_dvd_proved hdvd hmem
      have heq : u h = u g := by
        simpa [mul_inv_cancel_left] using hu g (g⁻¹ * h) h0
      rw [heq, mul_one, one_mul]
    · rw [ite_eq_right hmem, mul_zero, zero_mul]

/-- Full Proposition 4 `K_fd`-obstruction on any `Sl3zObstructionSystem`. -/
theorem sl3z_obstruction_system_proved (S : Sl3zObstructionSystem) :
    (∀ ℓ a, ‖S.Xop ℓ a‖ ≤ ‖a‖ ∧ ‖S.Yop ℓ a‖ ≤ ‖a‖) ∧
    (∀ a, S.z a ∈ S.Kfd) ∧
    ((∀ a u, S.pair u (S.z a) = 0) ↔ (∀ a, S.z a = 0)) := by
  have hne : Nonempty {u : S.BG // ‖u‖ ≤ 1} := ⟨⟨0, by simp⟩⟩
  refine ⟨?_, ?_, ?_⟩
  · intro ℓ a
    constructor
    · rw [S.pair_norm_eq]
      apply ciSup_le
      rintro ⟨u, hu⟩
      calc ‖S.pair u (S.Xop ℓ a)‖ ≤ ‖u‖ * ‖a‖ := S.Xop_bound ℓ a u
        _ ≤ 1 * ‖a‖ := mul_le_mul_of_nonneg_right hu (norm_nonneg a)
        _ = ‖a‖ := one_mul _
    · rw [S.pair_norm_eq]
      apply ciSup_le
      rintro ⟨u, hu⟩
      calc ‖S.pair u (S.Yop ℓ a)‖ ≤ ‖u‖ * ‖a‖ := S.Yop_bound ℓ a u
        _ ≤ 1 * ‖a‖ := mul_le_mul_of_nonneg_right hu (norm_nonneg a)
        _ = ‖a‖ := one_mul _
  · intro a
    apply S.annihilates_Afd_mem_Kfd
    intro u hu
    obtain ⟨ℓ₀, hℓ₀_pos, hcomm⟩ := S.congruence_commute u hu
    have hev : ∀ᶠ i in S.F,
        S.pair u (S.Xop (S.ℓsub i) a) - S.pair u (S.Yop (S.ℓsub i) a) = 0 :=
      (S.ℓsub_cofinal ℓ₀ hℓ₀_pos).mono fun i hi => sub_eq_zero.mpr (hcomm (S.ℓsub i) hi a)
    have ht0 : Filter.Tendsto
        (fun i => S.pair u (S.Xop (S.ℓsub i) a) - S.pair u (S.Yop (S.ℓsub i) a)) S.F (nhds 0) :=
      tendsto_const_nhds.congr' (hev.mono fun _ h => h.symm)
    exact tendsto_nhds_unique (S.z_weak_limit a u) ht0
  · exact ⟨fun h a => (S.pair_eq_zero_iff (S.z a)).mp (h a),
      fun h a u => (S.pair_eq_zero_iff (S.z a)).mpr (h a) u⟩

/-- Non-vacuity witness for `Sl3zObstructionSystem`. -/
theorem sl3zObstructionSystem_nonempty_proved : Nonempty Sl3zObstructionSystem := by
  refine ⟨{
    Csw := ℂ
    BG := ℂ
    CStar := ℂ
    pair := fun u x => u * x
    pair_norm_eq := fun x => by
      have hne : Nonempty {u : ℂ // ‖u‖ ≤ 1} := ⟨⟨0, by simp⟩⟩
      apply le_antisymm
      · refine le_ciSup_of_le ?_ ⟨1, by simp⟩ (by simp)
        refine ⟨‖x‖, ?_⟩
        rintro _ ⟨⟨u, hu⟩, rfl⟩
        calc ‖u * x‖ = ‖u‖ * ‖x‖ := norm_mul u x
          _ ≤ 1 * ‖x‖ := mul_le_mul_of_nonneg_right hu (norm_nonneg x)
          _ = ‖x‖ := one_mul _
      · apply ciSup_le
        rintro ⟨u, hu⟩
        calc ‖u * x‖ = ‖u‖ * ‖x‖ := norm_mul u x
          _ ≤ 1 * ‖x‖ := mul_le_mul_of_nonneg_right hu (norm_nonneg x)
          _ = ‖x‖ := one_mul _
    Afd := Set.univ
    Bfd := Set.univ
    Kfd := {0}
    annihilates_Afd_mem_Kfd := fun x hx => by
      have h1 := hx 1 trivial
      simpa using h1
    Xop := fun _ a => a
    Yop := fun _ a => a
    Xop_bound := fun _ a u => by rw [norm_mul]
    Yop_bound := fun _ a u => by rw [norm_mul]
    congruence_commute := fun _ _ => ⟨1, Nat.one_pos, fun _ _ _ => rfl⟩
    ι := ℕ
    F := Filter.atTop
    ℓsub := fun n => Nat.factorial n
    ℓsub_cofinal := fun ℓ₀ hℓ₀ =>
      Filter.eventually_atTop.mpr ⟨ℓ₀, fun n hn => Nat.dvd_factorial hℓ₀ hn⟩
    z := fun _ => 0
    z_weak_limit := fun a u => by
      simp
    pair_eq_zero_iff := fun x =>
      ⟨fun h => by simpa using h 1, fun h u => by simp [h]⟩
    normalized := True
    normalized_holds := trivial
  }⟩

end Rsw084
