module

public import SFMAT.Laplace.Basic
public import SFMAT.GammaBeta.Basic
public import SFMAT.Basic.Powers

/-!
# The Laplace transform of a generalized power

## Main results

* `SFMAT.laplace_vectorPower`: for the invariant measure the Laplace transform of `vectorPower s`
  at a positive definite `S` is `Γₘ(s) vectorPower s (S⁻¹)`.

## References

* Faraut and Korányi, *Analysis on Symmetric Cones*, Chapter VII.
-/

public noncomputable section

namespace SFMAT

variable {m : ℕ}

/-- The Laplace transform of a generalized power for the invariant measure is the vector gamma
function times the same power of the inverse argument. -/
theorem laplace_vectorPower (s : Fin m → ℂ) (ha : ∀ i, (i.val : ℝ) / 2 < (s i).re)
    {S : Mat m} (hs : S.PosDef) :
    HasIntegralOn (cone m)
      (fun X => etr (-(S * X)) * vectorPower s X * detPow X (-dimDivRank m))
      (coneGammaVec s * vectorPower s S⁻¹) := by
  sorry

end SFMAT
