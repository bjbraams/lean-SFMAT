module

public import SFMAT.Distributions.Basic
public import SFMAT.Hypergeometric.Basic

/-!
# Matrix gamma laws

## Main results

* `SFMAT.gammaDensity_laplace`: the Laplace transform of the gamma density is
  `det (1 + C S) ^ (-a)`; at `S = 0` it is the normalization.
* `SFMAT.gammaDensity_zonal`: the zonal moments.
* `SFMAT.gammaDensity_interval`: the gamma probability of the interval `0 < X < Y`, a Kummer
  function.

## References

* Muirhead, *Aspects of Multivariate Statistical Theory*, Chapter 3.
-/

public noncomputable section

namespace SFMAT

variable {m : ℕ} {a : ℝ} {C S Y : Mat m}

/-- The Laplace transform of the gamma density, including the normalization at `S = 0`. -/
theorem gammaDensity_laplace (ha : GammaConvergent m a) (hc : C.PosDef) (hs : S.PosSemidef) :
    HasIntegralOn (cone m) (fun X => gammaDensity a C X * etr (-(S * X)))
      (detPow (1 + C * S) (-↑a)) := by
  sorry

/-- The zonal moment of the gamma law is the zonal polynomial of the scale times a generalized
Pochhammer symbol. -/
theorem gammaDensity_zonal (ha : GammaConvergent m a) (hc : C.PosDef) (hy : Y.PosSemidef)
    {κ : Fin m → ℕ} (hκ : Antitone κ) :
    HasIntegralOn (cone m) (fun X => gammaDensity a C X * zonal κ (sqrtConj X Y))
      (partitionPochhammer (1 / 2) a κ * zonal κ (sqrtConj C Y)) := by
  sorry

/-- The gamma probability of the interval `0 < X < Y` is a Kummer function; at scalar `Y` it is
the distribution function of the largest eigenvalue. -/
theorem gammaDensity_interval (ha : GammaConvergent m a) (hc : C.PosDef) (hy : Y.PosDef) :
    HasIntegralOn (interval Y) (gammaDensity a C)
      (coneGamma m (dimDivRank m) / coneGamma m (a + dimDivRank m) * detPow Y a / detPow C a *
        kummer a (a + dimDivRank m) (-(sqrtConj Y C⁻¹))) := by
  sorry

end SFMAT
