/-
Copyright (c) 2026 Dave Goel.
Licensed under the Apache License, Version 2.0. See LICENSE and NOTICE.
-/
module

public import Mathlib.Algebra.Algebra.Basic
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.Lie.Ideal
public import Mathlib.Algebra.Lie.Nilpotent
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Topology.ContinuousMap.Algebra

/-!
# Definitions for Derivations, Connected-Group Obstructions, Lie Ideals, and Weil Weight Sums

Core definitions supporting Lemma 2.1 (`lem:quotient`), Proposition 2.2 (`prop:sl2r`),
Lemma 3.1 (`lem:levi-lift`), Lemma 3.2 (`lem:mautner`), Proposition 3.3 (`prop:case1`),
Lemma B.1 (`lem:n1`), Proposition 4.4 (`prop:spectral-gap`), Proposition 4.5 (`prop:case2`),
and Theorem 1 (`thm:connected`).
-/

@[expose] public section

namespace Rsw084

open scoped BigOperators

/-! ### 1. Algebraic Bimodule Derivations and Innerness -/

/-- A `ℂ`-linear derivation `D : A → E` into an `A`-bimodule with left action `lmul` and
right action `rmul`. -/
def IsBimoduleDerivation {A E : Type*} [Ring A] [AddCommGroup E] [Module ℂ A] [Module ℂ E]
    (lmul : A → E → E) (rmul : E → A → E) (D : A →ₗ[ℂ] E) : Prop :=
  ∀ a b : A, D (a * b) = lmul a (D b) + rmul (D a) b

/-- An inner derivation `D(a) = a · x - x · a` into an `A`-bimodule. -/
def IsInnerBimoduleDerivation {A E : Type*} [AddCommGroup A] [AddCommGroup E] [Module ℂ A] [Module ℂ E]
    (lmul : A → E → E) (rmul : E → A → E) (D : A →ₗ[ℂ] E) : Prop :=
  ∃ x : E, ∀ a : A, D a = lmul a x - rmul x a

/-! ### 2. Connected-Group Case 1 Ideal Splitting (`prop:case1`) -/

/-- A subalgebra `A ⊆ C(G, ℂ)` split as a direct sum `A = I ⊕ B` of a nonzero ideal `I` and a
complementary subalgebra `B` (automatically containing `1`). -/
structure ConnectedIdealSplitting (G : Type*) [TopologicalSpace G] where
  A : Subalgebra ℂ C(G, ℂ)
  I : Submodule ℂ C(G, ℂ)
  B : Subalgebra ℂ C(G, ℂ)
  I_sub_A : ∀ f ∈ I, f ∈ A
  B_sub_A : ∀ f ∈ B, f ∈ A
  mul_in_I : ∀ a ∈ A, ∀ f ∈ I, a * f ∈ I
  inter_eq_zero : ∀ f, f ∈ I → f ∈ B → f = 0
  I_nontrivial : ∃ f ∈ I, f ≠ 0
  /-- Direct-sum projections `p₁ : A → I` and `p₂ : A → B`. -/
  p1 : C(G, ℂ) → C(G, ℂ)
  p2 : C(G, ℂ) → C(G, ℂ)
  p1_mem : ∀ a ∈ A, p1 a ∈ I
  p2_mem : ∀ a ∈ A, p2 a ∈ B
  decomp : ∀ a ∈ A, p1 a + p2 a = a
  p1_on_I : ∀ u ∈ I, p1 u = u
  p2_on_I : ∀ u ∈ I, p2 u = 0

/-! ### 3. Case 2 / `SL(2, ℝ)` Additive-Exponent Quotient Algebra (`prop:sl2r`, `prop:case2`) -/

/-- A commutative Hausdorff topological `ℂ`-algebra `Q` with separately continuous multiplication
carrying an additive-exponent grading `V_t` (`t ∈ [0, δ)`) and continuous linear operator
`D : Q → Q` acting by `t` on `V_t`. -/
structure AdditiveQuotientData where
  Q : Type
  [commRingQ : CommRing Q]
  [algQ : Algebra ℂ Q]
  [topQ : TopologicalSpace Q]
  [t2Q : T2Space Q]
  [contAddQ : ContinuousAdd Q]
  [contSmulQ : ContinuousSMul ℂ Q]
  sep_cont_mul_left : ∀ a : Q, Continuous (fun b => a * b)
  sep_cont_mul_right : ∀ b : Q, Continuous (fun a => a * b)
  δ : ℝ
  δ_pos : 0 < δ
  D : Q →ₗ[ℂ] Q
  D_cont : Continuous D
  V : ℝ → Submodule ℂ Q
  D_on_V : ∀ t, 0 ≤ t → t < δ → ∀ u ∈ V t, D u = (t : ℂ) • u
  mul_add_lt : ∀ t₁ t₂, 0 ≤ t₁ → t₁ < δ → 0 ≤ t₂ → t₂ < δ → t₁ + t₂ < δ →
    ∀ u ∈ V t₁, ∀ v ∈ V t₂, u * v ∈ V (t₁ + t₂)
  mul_add_ge : ∀ t₁ t₂, 0 ≤ t₁ → t₁ < δ → 0 ≤ t₂ → t₂ < δ → δ ≤ t₁ + t₂ →
    ∀ u ∈ V t₁, ∀ v ∈ V t₂, u * v = 0
  span_dense : Dense (↑(⨆ t ∈ Set.Ico (0 : ℝ) δ, V t) : Set Q)
  nontrivial_pos : ∃ t, 0 < t ∧ t < δ ∧ ∃ u ∈ V t, u ≠ 0

attribute [instance] AdditiveQuotientData.commRingQ AdditiveQuotientData.algQ
  AdditiveQuotientData.topQ AdditiveQuotientData.t2Q
  AdditiveQuotientData.contAddQ AdditiveQuotientData.contSmulQ

/-! ### 4. Connected-Group Dichotomy (`thm:connected`) -/

/-- The two exhaustive structural obstructions for a non-amenable connected locally compact group
(Proposition 3.3 Case 1 vs Proposition 4.5 Case 2). -/
inductive NonAmenableConnectedObstruction (G : Type*) [TopologicalSpace G]
  | case1 : ConnectedIdealSplitting G → NonAmenableConnectedObstruction G
  | case2 : AdditiveQuotientData → NonAmenableConnectedObstruction G

/-! ### 5. Weil Metaplectic Weight Sums (`prop:spectral-gap`, Appendix B) -/

/-- Sum of positive `H`-weights `W_d = ∑_{j=0}^{d-1} (2j + 1)/2` on the Lagrangian of
`Sym^{2d-1}(ℝ²)`. -/
noncomputable def weilWeightSumOdd (d : ℕ) : ℝ :=
  ∑ j ∈ Finset.range d, ((2 * j + 1 : ℕ) : ℝ) / 2

/-- Sum of positive `H`-weights `W_e = ∑_{j=0}^{e-1} (j + 1)` on `U_+ ⊂ Sym^{2e}(ℝ²)`. -/
def weilWeightSumDual (e : ℕ) : ℝ :=
  ∑ j ∈ Finset.range e, ((j + 1 : ℕ) : ℝ)

/-! ### 6. Lie Bracket Span and Second Center of a Lie Algebra (`lem:n1`, `app:spectral-gap`) -/

/-- The `R`-submodule `[A, B]` spanned by Lie brackets `⁅x, y⁆` with `x ∈ A` and `y ∈ B`. -/
def lieBracketSpan (R L : Type*) [CommRing R] [LieRing L] [LieAlgebra R L]
    (A B : Set L) : Submodule R L :=
  Submodule.span R {z : L | ∃ x ∈ A, ∃ y ∈ B, z = ⁅x, y⁆}

/-- The center `z₁(m) = {x ∈ m | ∀ y, ⁅x, y⁆ = 0}` of a Lie algebra `m`. -/
def lieCenter1 (R m : Type*) [CommRing R] [LieRing m] [LieAlgebra R m] : LieIdeal R m :=
  LieModule.ker R m m

/-- The second center `z₂(m) = {x ∈ m | ∀ y, ⁅x, y⁆ ∈ z₁(m)}` of a Lie algebra `m`. -/
def lieCenter2 (R m : Type*) [CommRing R] [LieRing m] [LieAlgebra R m] : Set m :=
  {x : m | ∀ y : m, ⁅x, y⁆ ∈ lieCenter1 R m}

end Rsw084
