module

public import SFMAT.Cone.Basic

/-!
# Change of variables under inversion

## Main results

* `SFMAT.hasIntegralOn_inv`: the inversion `X ↦ X⁻¹` of the cone has Jacobian
  `(det X) ^ (-(m + 1))`.

## References

* Muirhead, *Aspects of Multivariate Statistical Theory*, Chapter 2.
-/

public noncomputable section

namespace SFMAT

variable {m : ℕ}

/-- The change of variables `X ↦ X⁻¹` on the cone. -/
theorem hasIntegralOn_inv {f : Mat m → ℂ} {z : ℂ} (hf : HasIntegralOn (cone m) f z) :
    HasIntegralOn (cone m) (fun X => f X⁻¹ * detPow X (-(2 * dimDivRank m))) z := by
  sorry

end SFMAT
