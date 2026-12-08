/-
Copyright (c) 2026 Dave Goel.
Licensed under the Apache License, Version 2.0. See LICENSE and NOTICE.
-/
module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Analysis.Complex.Trigonometric
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.Data.Nat.Factorial.Basic
public import Mathlib.Topology.Algebra.InfiniteSum.Defs

/-!
# Definitions for Rank-One Slow Duals, Kraljević Edge Lattices, and Hypergeometric Spherical Functions

Pure-Mathlib real/complex definitions supporting Lemma 4.1 (`lem:Fk`), Proposition 4.2 (`prop:slow-dual`),
and Proposition 4.3 (`prop:additivity`):
- Rising factorial (Pochhammer symbol) `pochhammerR` and Gauss hypergeometric series `hyp2F1`;
- Exact spherical functions `phiFamilyA` (`Spin(n,1)`, `n ≥ 3`) and `phiFamilyB` (`SU~(n,1)`, `n ≥ 1`);
- Exact scalar Hermitian-form ratio `scalarHermitianRatio` (`c_{p,q}(α, ν)`);
- Kraljević step-2 edge lattice `kraljevicLattice`, deleted sites `kraljevicDeleted`, and undeleted
  set `kraljevicUndeleted` for non-scalar `M~`-parameters;
- Central character `centralChar` on `Z(SU~(n,1)) ≅ ℤ`.
-/

@[expose] public section

namespace Rsw084

open scoped BigOperators

/-! ### 1. Rising Factorial and Gauss Hypergeometric Function `{}_2F_1` -/

/-- Rising factorial (Pochhammer symbol) `(a)_m = ∏_{j=0}^{m-1} (a + j)`. -/
def pochhammerR (a : ℝ) (m : ℕ) : ℝ :=
  ∏ j ∈ Finset.range m, (a + (j : ℝ))

/-- `m`-th Taylor term of the Gauss hypergeometric series `{}_2F_1(a, b; c; z)`. -/
noncomputable def hyp2F1Term (a b c z : ℝ) (m : ℕ) : ℝ :=
  (pochhammerR a m * pochhammerR b m) / (pochhammerR c m * (Nat.factorial m : ℝ)) * z ^ m

/-- Gauss hypergeometric series `{}_2F_1(a, b; c; z) = ∑_{m=0}^∞ ((a)_m (b)_m / ((c)_m m!)) z^m`. -/
noncomputable def hyp2F1 (a b c z : ℝ) : ℝ :=
  ∑' m : ℕ, hyp2F1Term a b c z m

/-! ### 2. Exact Spherical Functions for Family A (`Spin(n,1)`) and Family B (`SU~(n,1)`) -/

/-- Exact spherical function `φ_{0,t}(a_r) = (cosh r)^{-t} {}_2F_1(t/2, (t+1)/2; n/2; tanh^2 r)`
for Family A (`Spin(n, 1)`, `n ≥ 3`, `ρ = (n - 1)/2`). -/
noncomputable def phiFamilyA (n : ℕ) (t r : ℝ) : ℝ :=
  (Real.cosh r) ^ (-t) * hyp2F1 (t / 2) ((t + 1) / 2) ((n : ℝ) / 2) ((Real.tanh r) ^ 2)

/-- Exact spherical function `φ_{α,t}(a_r) = (cosh r)^{-t} {}_2F_1((t-|α|)/2, (t+|α|)/2; n; tanh^2 r)`
for Family B (`SU~(n, 1)`, `n ≥ 1`, `ρ = n`). -/
noncomputable def phiFamilyB (n : ℕ) (α t r : ℝ) : ℝ :=
  (Real.cosh r) ^ (-t) * hyp2F1 ((t - |α|) / 2) ((t + |α|) / 2) (n : ℝ) ((Real.tanh r) ^ 2)

/-- Leading asymptotic constant `c_A(n, t) = 2^t {}_2F_1(t/2, (t+1)/2; n/2; 1)`. -/
noncomputable def leadingConstA (n : ℕ) (t : ℝ) : ℝ :=
  (2 : ℝ) ^ t * hyp2F1 (t / 2) ((t + 1) / 2) ((n : ℝ) / 2) 1

/-- Leading asymptotic constant `c_B(n, α, t) = 2^t {}_2F_1((t-|α|)/2, (t+|α|)/2; n; 1)`. -/
noncomputable def leadingConstB (n : ℕ) (α t : ℝ) : ℝ :=
  (2 : ℝ) ^ t * hyp2F1 ((t - |α|) / 2) ((t + |α|) / 2) (n : ℝ) 1

/-! ### 3. Scalar Invariant Hermitian-Form Ratio `c_{p,q}(α, ν)` (Appendix A, Step 3(a)) -/

/-- Normalized invariant Hermitian-form ratio `c_{p,q}(α, ν)` on the `(p, q)`-type of
`I(σ_α^{sph}, n - t)` for `SU~(n, 1)` (`n ≥ 2`). -/
noncomputable def scalarHermitianRatio (n : ℕ) (α t : ℝ) (p q : ℕ) : ℝ :=
  (pochhammerR ((t + α) / 2) p / pochhammerR ((2 * (n : ℝ) - t + α) / 2) p) *
  (pochhammerR ((t - α) / 2) q / pochhammerR ((2 * (n : ℝ) - t - α) / 2) q)

/-! ### 4. Kraljević Step-2 Edge Lattice (Appendix A, Step 3(b)) -/

/-- Shift parameter `s(p) = (k + 3) + ∑_{j=0}^{k+1} p_j` for `SU~(k + 3, 1)` (`n = k + 3 ≥ 3`). -/
def kraljevicShift {k : ℕ} (p : Fin (k + 2) → ℝ) : ℝ :=
  ((k + 3 : ℕ) : ℝ) + ∑ j : Fin (k + 2), p j

/-- `j`-th deleted site `s_{j+1} = 2 p_j - 2(j + 1) + s(p)` inside Kraljević's step-2 lattice. -/
def kraljevicDeleted {k : ℕ} (p : Fin (k + 2) → ℝ) (j : Fin (k + 2)) : ℝ :=
  2 * p j - 2 * ((j : ℕ) + 1 : ℝ) + kraljevicShift p

/-- Step-2 edge lattice `L = s_1 + 2ℤ` for `SU~(k + 3, 1)`. -/
def kraljevicLattice {k : ℕ} (p : Fin (k + 2) → ℝ) : Set ℝ :=
  {x : ℝ | ∃ m : ℤ, x = kraljevicDeleted p 0 + 2 * (m : ℝ)}

/-- Undeleted edge coordinates `Λ = L \ {s_1, ..., s_{k+2}}`. -/
def kraljevicUndeleted {k : ℕ} (p : Fin (k + 2) → ℝ) : Set ℝ :=
  kraljevicLattice p \ Set.range (kraljevicDeleted p)

/-- Non-scalar integrality hypothesis on `p : Fin (k + 2) → ℝ`:
antitone, pairwise integer differences, and at least one gap `p_r - p_{r+1} ≥ 1`. -/
def IsNonScalarKraljevicParam {k : ℕ} (p : Fin (k + 2) → ℝ) : Prop :=
  Antitone p ∧
  (∀ i j : Fin (k + 2), ∃ z : ℤ, p i - p j = (z : ℝ)) ∧
  (∃ r : Fin (k + 1), 1 ≤ p r.castSucc - p r.succ)

/-! ### 5. Central Character on `Z(SU~(n,1)) ≅ ℤ` -/

/-- Value `ω_α(z_0) = exp(2π i α / (n + 1))` of the 1-dimensional `K~_1`-character on the generator
`z_0` of `Z(SU~(n, 1)) ≅ ℤ`. -/
noncomputable def centralChar (n : ℕ) (α : ℝ) : ℂ :=
  Complex.exp (2 * Real.pi * Complex.I * (α : ℂ) / ((n + 1 : ℕ) : ℂ))

end Rsw084
