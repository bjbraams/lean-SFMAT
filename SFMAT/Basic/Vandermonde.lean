module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import Mathlib.Order.Interval.Finset.Fin
public import Mathlib.LinearAlgebra.Vandermonde
import Mathlib.Algebra.Order.BigOperators.Ring.Finset

/-!
# The Vandermonde product

## Main definitions

* `SFMAT.vandermonde x = ∏_{i < j} (x i - x j)`: the Vandermonde product with descending
  powers, the denominator of the alternant quotients in the spectral integration formulas.

## Main results

* `SFMAT.abs_vandermonde`: its absolute value is that of the determinant of Mathlib's
  `Matrix.vandermonde`, which uses ascending powers.
-/

public noncomputable section

namespace SFMAT

open Finset

variable {m : ℕ}

/-- The Vandermonde product `∏_{i < j} (x i - x j)`, with the sign of the alternant of
descending powers. -/
def vandermonde (x : Fin m → ℝ) : ℝ :=
  ∏ i, ∏ j ∈ Ioi i, (x i - x j)

/-- The defining formula of `vandermonde`. -/
theorem vandermonde_def (x : Fin m → ℝ) : vandermonde x = ∏ i, ∏ j ∈ Ioi i, (x i - x j) := (rfl)

/-- The absolute value of the Vandermonde product is that of the Vandermonde determinant. -/
theorem abs_vandermonde (x : Fin m → ℝ) : |vandermonde x| = |(Matrix.vandermonde x).det| := by
  simp_rw [Matrix.det_vandermonde, vandermonde_def, abs_prod, abs_sub_comm]

end SFMAT
