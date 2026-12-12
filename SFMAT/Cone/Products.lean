module

public import SFMAT.Cone.Basic

/-!
# Symmetric representatives of products

For positive semidefinite `X` the matrix `sqrtConj X Y = X ^ (1 / 2) Y X ^ (1 / 2)` represents
the product argument `XY`: it has the characteristic polynomial of `XY`, and for two positive
semidefinite factors the spectrum does not depend on their order.

## Main results

* `SFMAT.charpoly_sqrtConj`: the representative has the characteristic polynomial of `XY`.
* `SFMAT.charpoly_sqrtConj_swap` and `SFMAT.det_one_sub_sqrtConj_swap`: exchanging two positive
  semidefinite factors preserves the characteristic polynomial, including singular factors.

## References

* DLMF §35.1.
-/

public noncomputable section

namespace SFMAT

open Matrix
open scoped MatrixOrder

variable {m : ℕ}

/-- The symmetric product representative has the characteristic polynomial
of the matrix product, including multiplicity at zero. -/
theorem charpoly_sqrtConj {X : Mat m} (hx : X.PosSemidef) (Y : Mat m) :
    (sqrtConj X Y).charpoly = (X * Y).charpoly := by
  rw [sqrtConj_def, charpoly_mul_comm, ← mul_assoc, CFC.sqrt_mul_sqrt_self X hx.nonneg]

/-- Exchanging two nonnegative factors preserves the entire characteristic polynomial. -/
theorem charpoly_sqrtConj_swap {X Y : Mat m} (hx : X.PosSemidef) (hy : Y.PosSemidef) :
    (sqrtConj X Y).charpoly = (sqrtConj Y X).charpoly := by
  rw [charpoly_sqrtConj hx, charpoly_sqrtConj hy, charpoly_mul_comm]

/-- For nonnegative factors the two symmetric representatives have the same
characteristic determinant at the identity, even for singular factors. -/
theorem det_one_sub_sqrtConj_swap {X Y : Mat m} (hx : X.PosSemidef) (hy : Y.PosSemidef) :
    (1 - sqrtConj X Y).det = (1 - sqrtConj Y X).det := by
  rw [sqrtConj_def, sqrtConj_def, det_one_sub_mul_comm, ← mul_assoc,
    CFC.sqrt_mul_sqrt_self X hx.nonneg, det_one_sub_mul_comm (CFC.sqrt Y * X), ← mul_assoc,
    CFC.sqrt_mul_sqrt_self Y hy.nonneg, det_one_sub_mul_comm]

end SFMAT
