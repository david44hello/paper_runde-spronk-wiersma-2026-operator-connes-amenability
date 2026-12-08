/-
Copyright (c) 2026 Dave Goel.
Licensed under the Apache License, Version 2.0. See LICENSE and NOTICE.
-/
module

public import Mathlib.Analysis.Normed.Operator.Basic
public import Mathlib.Analysis.Normed.Module.DoubleDual
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Data.Finsupp.Basic
public import Mathlib.MeasureTheory.Measure.MeasureSpaceDef

/-!
# Definitions for Operator Normal, Virtual Diagonals (Theorem 3)

Definitions supporting Theorem 3 (`thm:vdiag`):
1. Fubini slice characterization of separately weak*-continuous bounded bilinear forms on `B = C*`;
2. Non-unital dual Banach algebra predual-bimodule framework and the bidirectional Operator Johnson
   Criterion (proving unitality automatically in the forward direction);
3. Explicit discrete amenable and compact group diagonal constructions.
-/

@[expose] public section

namespace Rsw084

/-! ### 1. Fubini Predual Identification (Theorem 3(1)) -/

/-- A bounded bilinear form `Φ : B × B → ℂ` on `B = StrongDual ℂ C` is separately weak*-continuous
if for every fixed `u ∈ B`, `v ↦ Φ(u, v)` is evaluation at some `x ∈ C`, and symmetrically for
every fixed `v ∈ B`, `u ↦ Φ(u, v)` is evaluation at some `y ∈ C`. -/
def IsSeparatelyWeakStarCont {C : Type*} [NormedAddCommGroup C] [NormedSpace ℂ C]
    (Φ : StrongDual ℂ C →L[ℂ] StrongDual ℂ C →L[ℂ] ℂ) : Prop :=
  (∀ u : StrongDual ℂ C, ∃ x : C, ∀ v : StrongDual ℂ C, Φ u v = v x) ∧
  (∀ v : StrongDual ℂ C, ∃ y : C, ∀ u : StrongDual ℂ C, Φ u v = u y)

/-- A bounded bilinear form `Φ` lies in the Fubini product if its left and right slice maps
`S_u^L(Φ) := Φ(u, ·)` and `S_v^R(Φ) := Φ(·, v)` land in the canonical predual image of `C`
inside `B* = C**`. -/
def InFubiniProduct {C : Type*} [NormedAddCommGroup C] [NormedSpace ℂ C]
    (Φ : StrongDual ℂ C →L[ℂ] StrongDual ℂ C →L[ℂ] ℂ) : Prop :=
  (∀ u : StrongDual ℂ C, Φ u ∈ Set.range (NormedSpace.inclusionInDoubleDual ℂ C)) ∧
  (∀ v : StrongDual ℂ C,
    (ContinuousLinearMap.flip Φ) v ∈ Set.range (NormedSpace.inclusionInDoubleDual ℂ C))

/-! ### 2. Dual Banach Algebra Framework for the Operator Johnson Criterion (Theorem 3(2)) -/

/-- A (not assumed unital) dual Banach algebra `A = (A_*)^*` equipped with its space `CB2σ` of
separately weak*-continuous bounded bilinear forms, multiplication adjoint `m* : A_* → CB2σ`,
and induced multiplication `Δ_σ = (m*)^* : CB2σ^* → A`. -/
structure DualBanachAlg where
  /-- Predual `A_*` (complete Banach space). -/
  Pre : Type
  [normPre : NormedAddCommGroup Pre]
  [spacePre : NormedSpace ℂ Pre]
  [completePre : CompleteSpace Pre]
  /-- Dual Banach algebra `A = (A_*)^*` (not assumed unital!). -/
  A : Type
  [normA : NormedAddCommGroup A]
  [spaceA : NormedSpace ℂ A]
  [ringA : NonUnitalRing A]
  [smulCommA : SMulCommClass ℂ A A]
  [scalarTowerA : IsScalarTower ℂ A A]
  mul_bound : ∃ C : ℝ, ∀ a b : A, ‖a * b‖ ≤ C * ‖a‖ * ‖b‖
  /-- Duality pairing `⟨a, ψ⟩` between `A` and `A_*`, identifying `A` isometrically with `Pre*`. -/
  pair : A → Pre → ℂ
  pair_linear_left : ∀ (c : ℂ) (a b : A) (ψ : Pre), pair (c • a + b) ψ = c * pair a ψ + pair b ψ
  pair_linear_right : ∀ (c : ℂ) (a : A) (ψ₁ ψ₂ : Pre), pair a (c • ψ₁ + ψ₂) = c * pair a ψ₁ + pair a ψ₂
  pair_sep_A : ∀ a : A, (∀ ψ : Pre, pair a ψ = 0) → a = 0
  pair_bound : ∀ (a : A) (ψ : Pre), ‖pair a ψ‖ ≤ ‖a‖ * ‖ψ‖
  pair_norm_pre : ∀ (ψ : Pre) (r : ℝ), 0 ≤ r → (∀ a : A, ‖a‖ ≤ 1 → ‖pair a ψ‖ ≤ r) → ‖ψ‖ ≤ r
  /-- Separate weak*-continuity of multiplication in `A`. -/
  mul_weakStar_left : ∀ (b : A) (ψ : Pre), ∃ ψ' : Pre, ∀ a : A, pair (a * b) ψ = pair a ψ'
  mul_weakStar_right : ∀ (a : A) (ψ : Pre), ∃ ψ' : Pre, ∀ b : A, pair (a * b) ψ = pair b ψ'
  /-- Space `CB2σ(A, ℂ)` of separately weak*-continuous bounded bilinear forms on `A × A`. -/
  CB2σ : Type
  [normCB2 : NormedAddCommGroup CB2σ]
  [spaceCB2 : NormedSpace ℂ CB2σ]
  evalBilin : CB2σ → A → A → ℂ
  evalBilin_linear : ∀ (c : ℂ) (Φ Ψ : CB2σ) (a b : A),
    evalBilin (c • Φ + Ψ) a b = c * evalBilin Φ a b + evalBilin Ψ a b
  evalBilin_ext : ∀ Φ Ψ : CB2σ, (∀ a b : A, evalBilin Φ a b = evalBilin Ψ a b) → Φ = Ψ
  evalBilin_bound : ∀ Φ a b, ‖evalBilin Φ a b‖ ≤ ‖Φ‖ * ‖a‖ * ‖b‖
  /-- `A`-bimodule actions on `CB2σ`: `(a · Φ)(x, y) = Φ(x, y a)` and `(Φ · a)(x, y) = Φ(a x, y)`. -/
  actL : A → CB2σ →L[ℂ] CB2σ
  actR : A → CB2σ →L[ℂ] CB2σ
  eval_actL : ∀ a Φ x y, evalBilin (actL a Φ) x y = evalBilin Φ x (y * a)
  eval_actR : ∀ a Φ x y, evalBilin (actR a Φ) x y = evalBilin Φ (a * x) y
  actL_norm : ∃ C : ℝ, ∀ a : A, ‖actL a‖ ≤ C * ‖a‖
  actR_norm : ∃ C : ℝ, ∀ a : A, ‖actR a‖ ≤ C * ‖a‖
  /-- Multiplication adjoint `m* : A_* → CB2σ` given by `(m* ψ)(a, b) = ⟨ab, ψ⟩`. -/
  mStar : Pre →L[ℂ] CB2σ
  eval_mStar : ∀ ψ a b, evalBilin (mStar ψ) a b = pair (a * b) ψ
  /-- Induced multiplication map `Δ_σ : CB2σ* → A` satisfying `⟨Δ_σ M, ψ⟩ = M(m* ψ)`. -/
  Δσ : StrongDual ℂ CB2σ → A
  pair_Δσ : ∀ (M : StrongDual ℂ CB2σ) (ψ : Pre), pair (Δσ M) ψ = M (mStar ψ)
  /-- Elementary tensor `e ⊗ e` in `CB2σ*` evaluating `Φ ↦ Φ(e, e)`. -/
  diagElem : A → StrongDual ℂ CB2σ
  diagElem_eval : ∀ (e : A) (Φ : CB2σ), diagElem e Φ = evalBilin Φ e e
  /-- Slice functionals `Φ ↦ Φ(·, e)` and `Φ ↦ Φ(e, ·)` from `CB2σ` into `A_*`. -/
  sliceR : A → CB2σ → Pre
  sliceL : A → CB2σ → Pre
  pair_sliceR : ∀ e Φ a, pair a (sliceR e Φ) = evalBilin Φ a e
  pair_sliceL : ∀ e Φ a, pair a (sliceL e Φ) = evalBilin Φ e a
  /-- Reconstruction of `CB2σ` forms from separately weak*-continuous bounded bilinear maps,
  preserving the bilinear bound constant `C`. -/
  mkForm : ∀ (f : A → A → ℂ) (C : ℝ), 0 ≤ C →
    (∀ a b, ‖f a b‖ ≤ C * ‖a‖ * ‖b‖) →
    (∀ b : A, ∃ ψ : Pre, ∀ a : A, f a b = pair a ψ) →
    (∀ a : A, ∃ ψ : Pre, ∀ b : A, f a b = pair b ψ) →
    ∃ Φ : CB2σ, (∀ a b, evalBilin Φ a b = f a b) ∧ ‖Φ‖ ≤ C

attribute [instance] DualBanachAlg.normPre DualBanachAlg.spacePre DualBanachAlg.completePre
  DualBanachAlg.normA DualBanachAlg.spaceA DualBanachAlg.ringA
  DualBanachAlg.smulCommA DualBanachAlg.scalarTowerA
  DualBanachAlg.normCB2 DualBanachAlg.spaceCB2

/-- Existence of a two-sided identity `e ∈ A`. -/
def DualBanachAlg.IsUnital (D : DualBanachAlg) : Prop :=
  ∃ e : D.A, ∀ a : D.A, e * a = a ∧ a * e = a

/-- Dual left action `(a · M)(Φ) = M(Φ · a)` on `CB2σ*`. -/
noncomputable def DualBanachAlg.dualActL (D : DualBanachAlg) (a : D.A) (M : StrongDual ℂ D.CB2σ) :
    StrongDual ℂ D.CB2σ :=
  M.comp (D.actR a)

/-- Dual right action `(M · a)(Φ) = M(a · Φ)` on `CB2σ*`. -/
noncomputable def DualBanachAlg.dualActR (D : DualBanachAlg) (M : StrongDual ℂ D.CB2σ) (a : D.A) :
    StrongDual ℂ D.CB2σ :=
  M.comp (D.actL a)

/-- An operator normal, virtual diagonal for `D` is `M ∈ CB2σ*` satisfying
`a · M = M · a` and `a * Δ_σ M = a` for all `a ∈ A`. -/
def DualBanachAlg.IsNormalVirtualDiagonal (D : DualBanachAlg) (M : StrongDual ℂ D.CB2σ) : Prop :=
  (∀ a : D.A, D.dualActL a M = D.dualActR M a) ∧
  (∀ a : D.A, a * D.Δσ M = a)

/-- A dual, unital `A`-bimodule `E = (E_*)^*` relative to a two-sided unit `e ∈ A`
(not assumed normal). -/
structure DualUnitalBimodule (D : DualBanachAlg) (e : D.A) where
  EPre : Type
  [normEPre : NormedAddCommGroup EPre]
  [spaceEPre : NormedSpace ℂ EPre]
  E : Type
  [normE : NormedAddCommGroup E]
  [spaceE : NormedSpace ℂ E]
  epair : EPre → E → ℂ
  epair_linear_left : ∀ (c : ℂ) (φ₁ φ₂ : EPre) (x : E),
    epair (c • φ₁ + φ₂) x = c * epair φ₁ x + epair φ₂ x
  epair_linear_right : ∀ (c : ℂ) (φ : EPre) (x y : E),
    epair φ (c • x + y) = c * epair φ x + epair φ y
  epair_sep_E : ∀ x : E, (∀ φ : EPre, epair φ x = 0) → x = 0
  lmul : D.A → E → E
  rmul : E → D.A → E
  lmul_one : ∀ x : E, lmul e x = x
  rmul_one : ∀ x : E, rmul x e = x
  lmul_assoc : ∀ a b x, lmul (a * b) x = lmul a (lmul b x)
  rmul_assoc : ∀ x a b, rmul x (a * b) = rmul (rmul x a) b
  bimod_assoc : ∀ a x b, lmul a (rmul x b) = rmul (lmul a x) b
  lmul_add : ∀ a x y, lmul a (x + y) = lmul a x + lmul a y
  rmul_add : ∀ x y a, rmul (x + y) a = rmul x a + rmul y a
  /-- Predual bimodule actions `φ · a` and `a · φ` on `E_*` satisfying dual pairing. -/
  preR : EPre → D.A → EPre
  preL : D.A → EPre → EPre
  epair_lmul : ∀ φ a x, epair φ (lmul a x) = epair (preR φ a) x
  epair_rmul : ∀ φ x a, epair φ (rmul x a) = epair (preL a φ) x
  /-- Boundedness of the left action `‖⟨φ, a · x⟩‖ ≤ C ‖φ‖ ‖a‖ ‖x‖`. -/
  lmul_bound : ∃ C : ℝ, 0 ≤ C ∧ ∀ φ a x, ‖epair φ (lmul a x)‖ ≤ C * ‖φ‖ * ‖a‖ * ‖x‖
  /-- Reconstruct elements of `E = (E_*)^*` from bounded linear functionals on `E_*`. -/
  mkElem : (f : EPre → ℂ) →
    (∀ c φ₁ φ₂, f (c • φ₁ + φ₂) = c * f φ₁ + f φ₂) →
    (∃ C : ℝ, ∀ φ, ‖f φ‖ ≤ C * ‖φ‖) →
    {x : E // ∀ φ, epair φ x = f φ}

attribute [instance] DualUnitalBimodule.normEPre DualUnitalBimodule.spaceEPre
  DualUnitalBimodule.normE DualUnitalBimodule.spaceE

/-- A weak*-continuous, bounded derivation `Der : A → E` into a dual, unital `A`-bimodule `E`. -/
structure WeakStarBoundedDeriv (D : DualBanachAlg) (e : D.A) (E : DualUnitalBimodule D e) where
  toFun : D.A → E.E
  map_linear : ∀ (c : ℂ) (a b : D.A), toFun (c • a + b) = c • toFun a + toFun b
  deriv : ∀ a b : D.A, toFun (a * b) = E.lmul a (toFun b) + E.rmul (toFun a) b
  bound : ∃ C : ℝ, 0 ≤ C ∧ ∀ a : D.A, ‖toFun a‖ ≤ C * ‖a‖
  weakStarCont : ∀ φ : E.EPre, ∃ ψ : D.Pre, ∀ a : D.A, E.epair φ (toFun a) = D.pair a ψ

/-- Innerness of a weak*-continuous bounded derivation `Der : A → E`. -/
def WeakStarBoundedDeriv.IsInner {D : DualBanachAlg} {e : D.A} {E : DualUnitalBimodule D e}
    (Der : WeakStarBoundedDeriv D e E) : Prop :=
  ∃ x : E.E, ∀ a : D.A, Der.toFun a = E.lmul a x - E.rmul x a

/-! ### 3. Discrete Amenable & Compact Norm-1 Diagonal Constructions (Theorem 3(3)) -/

/-- Finite diagonal `d_φ = ∑_s φ(s) (δ_s ⊗ δ_s)` for a finitely supported function `φ : G →₀ ℂ`. -/
def discreteDiag {G : Type*} [DecidableEq G] (φ : G →₀ ℂ) (x y : G) : ℂ :=
  if x = y then φ x else 0

/-- Diagonal contraction `m(d)(x) = d(x, x)`. -/
def diagContract {G : Type*} (d : G → G → ℂ) (x : G) : ℂ := d x x

/-- Left pointwise `B(G)`-action `(u · d)(x, y) = u(x) d(x, y)`. -/
def diagLeftAct {G : Type*} (u : G → ℂ) (d : G → G → ℂ) (x y : G) : ℂ := u x * d x y

/-- Right pointwise `B(G)`-action `(d · u)(x, y) = d(x, y) u(y)`. -/
def diagRightAct {G : Type*} (d : G → G → ℂ) (u : G → ℂ) (x y : G) : ℂ := d x y * u y

end Rsw084
