module

public import SFMAT.GammaBeta.Basic

/-!
# Tricomi's confluent function of matrix argument

## Main definitions

* `SFMAT.psi a c X = ∫_{T > 0} etr (-XT) (det T) ^ (a - p) (det (1 + T)) ^ (c - a - p) dT / Γₘ(a)`,
  with `p = (m + 1) / 2`: the confluent hypergeometric function of the second kind. The integral
  converges absolutely for positive definite `X` and `GammaConvergent m a`; elsewhere the Bochner
  integral gives the junk value `0`.

## References

* DLMF §35.6.
-/

public noncomputable section

namespace SFMAT

variable {m : ℕ}

/-- Tricomi's confluent hypergeometric function of the second kind, by its integral over the
cone (DLMF §35.6). -/
def psi (a c : ℂ) (X : Mat m) : ℂ :=
  coneIntegral fun T => etr (-(X * T)) * riesz a T * detPow (1 + T) (c - a - dimDivRank m)

/-- The defining formula of `psi`. -/
theorem psi_def (a c : ℂ) (X : Mat m) :
    psi a c X =
      coneIntegral fun T => etr (-(X * T)) * riesz a T * detPow (1 + T) (c - a - dimDivRank m) :=
  (rfl)

end SFMAT
