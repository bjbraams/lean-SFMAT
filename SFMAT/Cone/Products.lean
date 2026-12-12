module

public import SFMAT.Basic.Cone

/-!
# Symmetric representatives of products

The product spectrum is independent of the order of the factors (DLMF §35.1).
-/

public noncomputable section

namespace SFMAT

open Matrix
open scoped MatrixOrder

variable {m : ℕ}

/-- The symmetric product representative has the characteristic polynomial
of the matrix product, including multiplicity at zero. -/
theorem charpoly_sand {X : Mat m} (hx : X.PosSemidef) (Y : Mat m) :
    (sand X Y).charpoly = (X * Y).charpoly := by
  rw [sand_def, charpoly_mul_comm, ← mul_assoc, CFC.sqrt_mul_sqrt_self X hx.nonneg]

/-- Exchanging two nonnegative factors preserves the entire characteristic polynomial. -/
theorem charpoly_sand_swap {X Y : Mat m} (hx : X.PosSemidef) (hy : Y.PosSemidef) :
    (sand X Y).charpoly = (sand Y X).charpoly := by
  rw [charpoly_sand hx, charpoly_sand hy, charpoly_mul_comm]

/-- For nonnegative factors the two symmetric representatives have the same
characteristic determinant at the identity, even for singular factors. -/
theorem det_one_sub_sand_swap [NeZero m] {X Y : Mat m} (hx : X.PosSemidef) (hy : Y.PosSemidef) :
    (1 - sand X Y).det = (1 - sand Y X).det := by
  rw [sand_def, sand_def, det_one_sub_mul_comm, ← mul_assoc, CFC.sqrt_mul_sqrt_self X hx.nonneg,
    det_one_sub_mul_comm (CFC.sqrt Y * X), ← mul_assoc, CFC.sqrt_mul_sqrt_self Y hy.nonneg,
    det_one_sub_mul_comm]

end SFMAT
