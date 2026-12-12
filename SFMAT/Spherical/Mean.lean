module

public import SFMAT.Spherical.Basic

/-!
# The product formula for spherical functions

## Main results

* `SFMAT.spherical_product`: the orthogonal average of `φₛ(X^(1/2) U Y Uᵀ X^(1/2))` is
  `φₛ(X) φₛ(Y)`, the functional equation of the spherical functions of the cone.

## References

* Faraut and Korányi, *Analysis on Symmetric Cones*, Chapter XIV.
-/

public noncomputable section

namespace SFMAT

open Matrix

variable {m : ℕ} {X Y : Mat m}

/-- The spherical functions of the cone satisfy the product formula. -/
theorem spherical_product (s : Fin m → ℂ) (hx : X.PosDef) (hy : Y.PosDef) :
    HasIntegral (orthogonalHaar m)
      (fun U => sphericalMean s (sqrtConj X ((U : Mat m) * Y * (U : Mat m)ᵀ)))
      (sphericalMean s X * sphericalMean s Y) := by
  sorry

end SFMAT
