module

public import SFMAT.Basic.Powers

/-!
# Laplace transform of a generalized power

Leading minors of the inverse occur in the image (Faraut and Korányi,
Analysis on Symmetric Cones, Chapter VII).
-/

public noncomputable section

namespace SFMAT

variable {m : ℕ} [NeZero m]

/-- The transform of a vector power with invariant measure is a gamma product
times the same power of the inverse argument. -/
theorem laplace_vectorPower (s : Fin m → ℂ) (ha : ∀ i, (i.val : ℝ) / 2 < (s i).re)
    {S : Mat m} (hs : S.PosDef) :
    EvalOn (cone m)
      (fun X => etr (-(S * X)) * vectorPower s X * detPow (X : Mat m) (-halfDim m))
      (gammaVec s * vectorPower s S⁻¹) := by
  sorry

end SFMAT
