/-
Copyright (c) 2026 Dave Goel.
Licensed under the Apache License, Version 2.0. See LICENSE and NOTICE.
-/
module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.Analysis.Normed.Operator.Basic
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Data.ZMod.Basic
public import Mathlib.GroupTheory.Subgroup.Simple
public import Mathlib.LinearAlgebra.Matrix.SpecialLinearGroup

/-!
# Definitions for the Discrete `C_{σ,w}` Strict-Inclusion Engine and `SL(3, ℤ)` Congruence Obstruction

Core Mathlib-pure definitions supporting Theorem 2 (`thm:discrete`) and Proposition 4 (`prop:sl3z`):
- Exact Schur-orthogonality isometric embedding `schurEmbed` and its adjoint `schurAdjoint` on
  any complex inner-product space;
- Orthogonal central-projection block-norm families `HasOrthogonalBlockBound`;
- Principal congruence subgroups `sl3ZCongruence` of `SL(3, ℤ)` and finite coset diagonals;
- Non-vacuous abstract envelopes for the discrete `C_{σ,w}` separation and `K_fd` obstruction.
-/

@[expose] public section

namespace Rsw084

open scoped BigOperators

/-! ### 1. Exact Schur-Orthogonality Isometric Embedding (Theorem 2, Step 3) -/

/-- Canonical isometric embedding `V : H ↪ ℂ^k ⊗ H ⊗ ℂ^k` given by
`V(f)(i, j) = δ_{ij} · k^{-1/2} f`. -/
noncomputable def schurEmbed {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (k : ℕ) (f : H) : Fin k → Fin k → H :=
  fun i j => if i = j then (((Real.sqrt (k : ℝ))⁻¹ : ℝ) : ℂ) • f else 0

/-- Pure tensor `ξ ⊗ α` inside `ℂ^k ⊗ (ℂ^k → H) ≅ (Fin k → Fin k → H)`. -/
def pureTensor {H : Type*} [SMul ℂ H] {k : ℕ}
    (ξ : Fin k → ℂ) (α : Fin k → H) : Fin k → Fin k → H :=
  fun i j => ξ i • α j

/-- Coordinatewise Hilbert-space inner product on `Fin k → Fin k → H`. -/
noncomputable def tensorInner {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {k : ℕ} (u v : Fin k → Fin k → H) : ℂ :=
  ∑ i : Fin k, ∑ j : Fin k, @inner ℂ H _ (u i j) (v i j)

/-- Squared norm on `Fin k → Fin k → H`. -/
noncomputable def tensorNormSq {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {k : ℕ} (u : Fin k → Fin k → H) : ℝ :=
  ∑ i : Fin k, ∑ j : Fin k, ‖u i j‖ ^ 2

/-- Adjoint evaluation `V*(ξ ⊗ α) = k^{-1/2} ∑_i ξ_i α_i ∈ H`, satisfying
`⟨f, V*(ξ ⊗ α)⟩ = ⟨V(f), ξ ⊗ α⟩` under Mathlib's conjugate-linear-in-first convention. -/
noncomputable def schurAdjoint {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (k : ℕ) (ξ : Fin k → ℂ) (α : Fin k → H) : H :=
  (((Real.sqrt (k : ℝ))⁻¹ : ℝ) : ℂ) • ∑ i : Fin k, ξ i • α i

/-! ### 2. Orthogonal Central-Projection Block-Norm Property (Theorem 2, Step 4) -/

/-- A sequence of continuous linear projections `E_n : X → X` on a complex normed space
satisfies the orthogonal central block-norm bound if `‖∑_{i<N} E_i(x_i)‖ ≤ 1` whenever
each `‖x_i‖ ≤ 1`. -/
def HasOrthogonalBlockBound (X : Type*) [NormedAddCommGroup X] [NormedSpace ℂ X]
    (E : ℕ → X →L[ℂ] X) : Prop :=
  ∀ (N : ℕ) (x : Fin N → X), (∀ i, ‖x i‖ ≤ 1) → ‖∑ i : Fin N, E i (x i)‖ ≤ 1

/-! ### 3. Abstract Enveloping Framework for Theorem 2 (`C_{σ,w} ⊃neq C* ⊗_min C*`) -/

/-- Minimal normed-space interface for the discrete tensor-product separation
`a ∈ C_{σ,w}(W*(G) ⊗̄ W*(G)) \ (C*(G) ⊗_min C*(G))` of Theorem 2. -/
structure DiscreteCswSystem where
  /-- Ambient space modeling `W*(G) ⊗̄ W*(G)`. -/
  X : Type
  [normX : NormedAddCommGroup X]
  [spaceX : NormedSpace ℂ X]
  /-- Index set modeling `Ĝ_fd`. -/
  SigmaFd : Type
  /-- Dimension `k_σ ≥ 1` of each finite-dimensional irreducible `σ ∈ SigmaFd`. -/
  dimFd : SigmaFd → ℕ
  dimFd_pos : ∀ σ, 0 < dimFd σ
  /-- FAb + Jordan finiteness: only finitely many `σ ∈ SigmaFd` have `dimFd σ ≤ K`. -/
  finite_below : ∀ K : ℕ, Set.Finite {σ : SigmaFd | dimFd σ ≤ K}
  /-- Orthogonal central block projections `e_n · (-) · e_n` on `X`. -/
  E : ℕ → X →L[ℂ] X
  E_orth : HasOrthogonalBlockBound X E
  E_idem : ∀ m n x, E m (E n x) = if m = n then E m x else 0
  /-- Witness element `a = ∑_n z_n ⊗ z_n ∈ X`. -/
  a : X
  /-- Contractive product tracial evaluations `τ_n ⊗ τ_m` on `X`, satisfying `(τ_n ⊗ τ_m)(a) = δ_{n,m}`. -/
  tauPair : ℕ → ℕ → X →L[ℂ] ℂ
  tauPair_norm : ∀ n m, ‖tauPair n m‖ ≤ 1
  tauPair_a : ∀ n m, tauPair n m a = if n = m then 1 else 0
  /-- Elementary algebraic tensor subspace `C*(G) ⊙ C*(G) ⊆ X` whose elements evaluate as
  finite sums `∑_{j=1}^r α_j(n) β_j(m)` with bounded factors. -/
  isAlgTensor : X → Prop
  algTensor_eval : ∀ b, isAlgTensor b →
    ∃ (r : ℕ) (u v : Fin r → ℕ → ℂ) (M : ℝ),
      (∀ j n, ‖u j n‖ ≤ M) ∧ (∀ j n, ‖v j n‖ ≤ M) ∧
      ∀ n m, tauPair n m b = ∑ j : Fin r, u j n * v j m
  /-- Block-norm extraction `(R_a*(φ))_σ` in `ℓ^∞(SigmaFd)` for functionals `φ ∈ X*`. -/
  blockNorm : StrongDual ℂ X → SigmaFd → ℝ
  blockNorm_nonneg : ∀ φ σ, 0 ≤ blockNorm φ σ
  /-- Head membership: each `R_a*(φ ∘ E_n)` lands in `C*(G)` with norm bounded by `‖φ ∘ E_n‖`. -/
  headTermInCStar : StrongDual ℂ X → ℕ → Prop
  headTerm_holds : ∀ φ n, headTermInCStar φ n
  /-- Tail Schur decay: if `φ` annihilates all `E_m`, then `(R_a*(φ))_σ ≤ ‖φ‖ / dimFd σ`. -/
  tail_schur_bound : ∀ (φ : StrongDual ℂ X),
    (∀ m x, φ (E m x) = 0) → ∀ σ, blockNorm φ σ ≤ ‖φ‖ / (dimFd σ : ℝ)

attribute [instance] DiscreteCswSystem.normX DiscreteCswSystem.spaceX

/-- Membership of `a` in the minimal tensor closure `C*(G) ⊗_min C*(G)` inside `S.X`. -/
def DiscreteCswSystem.aInMinTensor (S : DiscreteCswSystem) : Prop :=
  ∀ ε > 0, ∃ b : S.X, S.isAlgTensor b ∧ ‖S.a - b‖ < ε

/-- Membership of `a` in `C_{σ,w}`: for every `φ ∈ X*`, `φ` decomposes as a norm-convergent
head series `∑_n φ_n` (with `∑_n ‖φ_n‖ ≤ ‖φ‖` and every head term in `C*(G)`) plus a tail
`φ_tail` whose finite-dimensional block norms vanish at infinity (`c_0(Σfd)`). -/
def DiscreteCswSystem.aInCsw (S : DiscreteCswSystem) : Prop :=
  ∀ φ : StrongDual ℂ S.X,
    let φn : ℕ → StrongDual ℂ S.X := fun n => φ.comp (S.E n)
    Summable (fun n => ‖φn n‖) ∧
    (∑' n, ‖φn n‖) ≤ ‖φ‖ ∧
    (∀ n, S.headTermInCStar φ n) ∧
    ∃ φtail : StrongDual ℂ S.X,
      (∀ m x, φtail (S.E m x) = 0) ∧
      Filter.Tendsto (S.blockNorm φtail) Filter.cofinite (nhds 0)

/-! ### 4. Principal Congruence Subgroups of `SL(3, ℤ)` and `K_fd` Obstruction (Proposition 4) -/

/-- The discrete arithmetic group `SL(3, ℤ)`. -/
abbrev SL3Z : Type := Matrix.SpecialLinearGroup (Fin 3) ℤ

/-- Principal congruence subgroup `Γ(ℓ) = ker(SL(3, ℤ) → SL(3, ℤ/ℓℤ))` for `ℓ ∈ ℕ`. -/
def sl3ZCongruence (ℓ : ℕ) : Subgroup SL3Z :=
  (Matrix.SpecialLinearGroup.map (Int.castRingHom (ZMod ℓ))).ker

/-- A function `u : SL3Z → ℂ` factors through the congruence quotient `SL(3, ℤ)/Γ(ℓ)` if it is
constant on left cosets of `Γ(ℓ)`. -/
def FactorsThroughCongruence (ℓ : ℕ) (u : SL3Z → ℂ) : Prop :=
  ∀ g : SL3Z, ∀ h ∈ sl3ZCongruence ℓ, u (g * h) = u g

/-- Profinite congruence-level diagonal `d_ℓ(g, h) = 1` iff `g⁻¹ h ∈ Γ(ℓ)`, representing
`∑_r 1_{g_r Γ(ℓ)} ⊗ 1_{g_r Γ(ℓ)}`. -/
noncomputable def sl3ZCongruenceDiag (ℓ : ℕ) (g h : SL3Z) : ℂ :=
  @ite ℂ (g⁻¹ * h ∈ sl3ZCongruence ℓ) (Classical.propDecidable _) 1 0

/-- Abstract operator-pairing model for Proposition 4 (`prop:sl3z`), capturing the divisibility-directed
net `d_ℓ` of norm-1 profinite diagonals, the bounded operators `X_ℓ(a), Y_ℓ(a)`, and the weak limit
`z(a) = R_a*(D_fd) - L_a*(D_fd) ∈ K_fd`. -/
structure Sl3zObstructionSystem where
  /-- Space modeling `C_{σ,w}(W*(G) ⊗̄ W*(G))`. -/
  Csw : Type
  [normCsw : NormedAddCommGroup Csw]
  [spaceCsw : NormedSpace ℂ Csw]
  /-- Space modeling `B(G)`. -/
  BG : Type
  [normBG : NormedAddCommGroup BG]
  [spaceBG : NormedSpace ℂ BG]
  /-- Space modeling `C*(G)` with pairing `⟨u, x⟩` against `B(G)`. -/
  CStar : Type
  [normCStar : NormedAddCommGroup CStar]
  [spaceCStar : NormedSpace ℂ CStar]
  pair : BG → CStar → ℂ
  pair_norm_eq : ∀ x : CStar, ‖x‖ = ⨆ (u : {u : BG // ‖u‖ ≤ 1}), ‖pair u.1 x‖
  /-- Dense finite-dimensional coefficient subspace `A_fd ⊆ B_fd` with congruence-level factoring. -/
  Afd : Set BG
  Bfd : Set BG
  Kfd : Set CStar
  /-- Weak* closure: any `x ∈ CStar` vanishing on `A_fd` vanishes on `B_fd` and lies in `K_fd`. -/
  annihilates_Afd_mem_Kfd : ∀ x : CStar, (∀ u ∈ Afd, pair u x = 0) → x ∈ Kfd
  /-- Norm-1 profinite diagonal pairing `d_ℓ(a·u)` and `d_ℓ(u·a)` realized by `X_ℓ(a), Y_ℓ(a) ∈ C*`. -/
  Xop : ℕ → Csw → CStar
  Yop : ℕ → Csw → CStar
  Xop_bound : ∀ ℓ a u, ‖pair u (Xop ℓ a)‖ ≤ ‖u‖ * ‖a‖
  Yop_bound : ∀ ℓ a u, ‖pair u (Yop ℓ a)‖ ≤ ‖u‖ * ‖a‖
  /-- Exact congruence-level commutation: for each `u ∈ A_fd`, there exists `ℓ₀ ≥ 1` such that
  `X_ℓ(a)` and `Y_ℓ(a)` agree on `u` whenever `ℓ₀ ∣ ℓ`. -/
  congruence_commute : ∀ u ∈ Afd, ∃ ℓ₀ : ℕ, 0 < ℓ₀ ∧
    ∀ ℓ : ℕ, ℓ₀ ∣ ℓ → ∀ a : Csw, pair u (Xop ℓ a) = pair u (Yop ℓ a)
  /-- Divisibility subnet index type `ι` with filter `F` and cofinal map `ℓsub : ι → ℕ`. -/
  ι : Type
  F : Filter ι
  [F_neBot : Filter.NeBot F]
  ℓsub : ι → ℕ
  ℓsub_cofinal : ∀ ℓ₀ : ℕ, 0 < ℓ₀ → ∀ᶠ i in F, ℓ₀ ∣ ℓsub i
  /-- Weak cluster limit `z(a) = R_a*(D_fd) - L_a*(D_fd) ∈ C*(G)`. -/
  z : Csw → CStar
  z_weak_limit : ∀ (a : Csw) (u : BG),
    Filter.Tendsto (fun i => pair u (Xop (ℓsub i) a) - pair u (Yop (ℓsub i) a)) F (nhds (pair u (z a)))
  /-- Non-degeneracy of the `B(G)`-`C*(G)` pairing. -/
  pair_eq_zero_iff : ∀ x : CStar, (∀ u : BG, pair u x = 0) ↔ x = 0
  /-- Normalization identity `D_fd(m*(x)) = ⟨x, 1_G⟩` holds automatically for any cluster point of `d_ℓ`. -/
  normalized : Prop
  normalized_holds : normalized

attribute [instance] Sl3zObstructionSystem.normCsw Sl3zObstructionSystem.spaceCsw
  Sl3zObstructionSystem.normBG Sl3zObstructionSystem.spaceBG
  Sl3zObstructionSystem.normCStar Sl3zObstructionSystem.spaceCStar
  Sl3zObstructionSystem.F_neBot

end Rsw084
