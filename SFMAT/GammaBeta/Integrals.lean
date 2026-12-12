module

public import SFMAT.Laplace.Powers

/-!
# The gamma and beta integrals

## Main results

* `SFMAT.coneGamma_integral`: `∫_{X > 0} etr (-X) (det X) ^ (a - p) dX = Γₘ(a)`, with
  `p = (m + 1) / 2`.
* `SFMAT.coneBeta_integral_interval`: the beta integral over the interval `0 < Y < X`.
* `SFMAT.coneBeta_integral`: Euler's beta integral over `0 < X < 1`.
* `SFMAT.coneBetaPrime_integral`: the beta integral of the second kind over the cone.
* `SFMAT.riesz_convolution`: the additive convolution of two Riesz densities is the Riesz density
  for the sum of the parameters.

## References

* DLMF §35.3.
-/

public noncomputable section

namespace SFMAT

open Matrix

variable {m : ℕ} {a b : ℂ}

/-- The gamma integral of the cone. It is the Laplace transform of the Riesz density at the
identity. -/
theorem coneGamma_integral (ha : GammaConvergent m a) :
    HasIntegralOn (cone m) (fun X => etr (-X) * detPow X (a - dimDivRank m)) (coneGamma m a) := by
  have h := (laplace_riesz ha PosDef.one).const_mul (coneGamma m a)
  rw [detPow_one, mul_one] at h
  refine h.congr_symm fun X => ?_
  rw [one_mul, riesz_def, mul_comm (coneGamma m a), mul_assoc,
    div_mul_cancel₀ _ ha.coneGamma_ne_zero]

/-- The beta integral over the matrix interval `0 < Y < X` for positive definite `X`. -/
theorem coneBeta_integral_interval (ha : GammaConvergent m a) (hb : GammaConvergent m b)
    {X : Mat m} (hx : X.PosDef) :
    HasIntegralOn (interval X)
      (fun Y => detPow Y (a - dimDivRank m) * detPow (X - Y) (b - dimDivRank m))
      (coneBeta m a b * detPow X (a + b - dimDivRank m)) := by
  sorry

/-- Euler's beta integral on the matrix interval `0 < X < 1`. -/
theorem coneBeta_integral (ha : GammaConvergent m a) (hb : GammaConvergent m b) :
    HasIntegralOn (interval (1 : Mat m))
      (fun X => detPow X (a - dimDivRank m) * detPow (1 - X) (b - dimDivRank m))
      (coneBeta m a b) := by
  simpa using coneBeta_integral_interval ha hb PosDef.one

/-- The beta integral of the second kind on the cone. -/
theorem coneBetaPrime_integral (ha : GammaConvergent m a) (hb : GammaConvergent m b) :
    HasIntegralOn (cone m) (fun X => detPow X (a - dimDivRank m) * detPow (1 + X) (-(a + b)))
      (coneBeta m a b) := by
  sorry

/-- The additive convolution of the Riesz densities of parameters `a` and `b` is the Riesz
density of parameter `a + b`. -/
theorem riesz_convolution (ha : GammaConvergent m a) (hb : GammaConvergent m b) {X : Mat m}
    (hx : X.PosDef) :
    HasIntegralOn (interval X) (fun Y => riesz a (X - Y) * riesz b Y) (riesz (a + b) X) := by
  have hΓa := ha.coneGamma_ne_zero
  have hΓb := hb.coneGamma_ne_zero
  have h := (coneBeta_integral_interval hb ha hx).const_mul (coneGamma m a * coneGamma m b)⁻¹
  have hv : (coneGamma m a * coneGamma m b)⁻¹ *
      (coneBeta m b a * detPow X (b + a - dimDivRank m)) = riesz (a + b) X := by
    rw [riesz_def, coneBeta_def, add_comm b a]
    field_simp
  rw [hv] at h
  refine h.congr_symm fun Y => ?_
  rw [riesz_def, riesz_def]
  ring

end SFMAT
