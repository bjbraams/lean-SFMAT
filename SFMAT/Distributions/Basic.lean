module

public import SFMAT.GammaBeta.Basic

/-!
# Matrix gamma densities

## Main definitions

* `SFMAT.gammaDensity a C X = (det C) ^ (-a) etr (-C⁻¹ X) (det X) ^ (a - p) / Γₘ(a)`, with
  `p = (m + 1) / 2`: the density on the cone of the matrix gamma law with shape `a` and scale `C`.
  It is a probability density for positive definite `C` and `GammaConvergent m a`. The scale `C`
  is twice the covariance in the Wishart convention.

## References

* Muirhead, *Aspects of Multivariate Statistical Theory*, Chapter 3.
-/

public noncomputable section

namespace SFMAT

variable {m : ℕ}

/-- The matrix gamma density with real shape `a` and scale `C`, on the cone (Muirhead,
Chapter 3). -/
def gammaDensity (a : ℝ) (C X : Mat m) : ℂ :=
  detPow C (-↑a) * etr (-(C⁻¹ * X)) * riesz a X

/-- The defining formula of `gammaDensity`. -/
theorem gammaDensity_def (a : ℝ) (C X : Mat m) :
    gammaDensity a C X = detPow C (-↑a) * etr (-(C⁻¹ * X)) * riesz a X := (rfl)

end SFMAT
