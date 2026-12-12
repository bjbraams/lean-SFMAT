module

public import SFMAT.Zonal.Basic
public import SFMAT.GammaBeta.Basic

/-!
# Product, Laplace and beta integrals of zonal polynomials

## Main results

* `SFMAT.hasIntegral_zonal_sqrtConj`: the orthogonal average of `Cκ(X^(1/2) U Y Uᵀ X^(1/2))` is
  `Cκ(X) Cκ(Y) / Cκ(1)`.
* `SFMAT.laplace_zonal`: Laplace integration against a Riesz density multiplies by the generalized
  Pochhammer symbol `[a]κ`.
* `SFMAT.beta_zonal`: integration against the beta density multiplies by `[a]κ / [a + b]κ`.

## References

* DLMF §35.4.
-/

public noncomputable section

namespace SFMAT

open Matrix

variable {m : ℕ} {κ : Fin m → ℕ} {X Y S : Mat m} {a b : ℂ}

/-- The functional equation of zonal polynomials: averaging over relative rotations separates
the two positive semidefinite arguments. -/
theorem hasIntegral_zonal_sqrtConj (hκ : Antitone κ) (hx : X.PosSemidef) (hy : Y.PosSemidef) :
    HasIntegral (orthogonalHaar m)
      (fun U => zonal κ (sqrtConj X ((U : Mat m) * Y * (U : Mat m)ᵀ)))
      (zonal κ X * zonal κ Y / zonalMass κ) := by
  sorry

/-- Laplace integration of a zonal polynomial against a Riesz density introduces the generalized
Pochhammer symbol. -/
theorem laplace_zonal (hκ : Antitone κ) (ha : GammaConvergent m a) (hs : S.PosDef)
    (hy : Y.PosSemidef) :
    HasIntegralOn (cone m) (fun T => etr (-(S * T)) * riesz a T * zonal κ (sqrtConj T Y))
      (partitionPochhammer (1 / 2) a κ * detPow S (-a) * zonal κ (sqrtConj S⁻¹ Y)) := by
  sorry

/-- Integration of a zonal polynomial against the beta density multiplies it by a quotient of
generalized Pochhammer symbols. -/
theorem beta_zonal (hκ : Antitone κ) (ha : GammaConvergent m a) (hb : GammaConvergent m b)
    (hy : Y.IsHermitian) :
    HasIntegralOn (interval (1 : Mat m)) (fun U => betaKernel a b U * zonal κ (sqrtConj U Y))
      (partitionPochhammer (1 / 2) a κ / partitionPochhammer (1 / 2) (a + b) κ * zonal κ Y) := by
  sorry

end SFMAT
