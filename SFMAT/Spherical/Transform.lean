module

public import SFMAT.Spherical.Basic

/-!
# The spherical transform of invariant functions

## Main results

* `SFMAT.sphericalTransform_radialConvolution`: the spherical transform turns the invariant
  convolution of two radial compactly supported functions into multiplication.

## References

* Faraut and Korányi, *Analysis on Symmetric Cones*, Chapter XIV.
-/

public noncomputable section

namespace SFMAT

variable {m : ℕ}

/-- The spherical transform of an invariant convolution is the product of the transforms. -/
theorem sphericalTransform_radialConvolution {f g : Mat m → ℂ} (hf : RadialCompact f)
    (hg : RadialCompact g) (s : Fin m → ℂ) :
    HasIntegralOn (cone m)
      (fun X => radialConvolution f g X * sphericalMean s X * detPow X (-dimDivRank m))
      (sphericalTransform f s * sphericalTransform g s) := by
  sorry

end SFMAT
