module

public import SFMAT.Laplace.Vector

/-!
# Transforms of determinant powers

## Main results

* `SFMAT.laplace_riesz`: the Laplace transform of the Riesz density is `(det X) ^ (-a)`. It is
  the case of a constant exponent vector in `SFMAT.laplace_vectorPower`.
* `SFMAT.kober_left_integral` and `SFMAT.kober_right_integral`: the two Kober fractional
  integrals act diagonally on determinant powers.

## References

* Herz, *Bessel functions of matrix argument*.
-/

public noncomputable section

namespace SFMAT

variable {m : ℕ} {a u s : ℂ} {X : Mat m}

/-- The Laplace transform of the Riesz density at a positive definite argument is the reciprocal
determinant power. -/
theorem laplace_riesz (ha : GammaConvergent m a) (hx : X.PosDef) :
    HasIntegralOn (cone m) (fun Y => etr (-(X * Y)) * riesz a Y) (detPow X (-a)) := by
  have hΓ := ha.coneGamma_ne_zero
  have hs (i : Fin m) : (i.val : ℝ) / 2 < ((fun _ => a) i).re := by
    rw [gammaConvergent_iff] at ha
    have hi : (i.val : ℝ) + 1 ≤ m := by exact_mod_cast i.isLt
    dsimp only
    linarith
  have h := (laplace_vectorPower (fun _ => a) hs hx).const_mul (coneGamma m a)⁻¹
  rw [vectorPower_const, coneGammaVec_const, detPow_inv hx.det_pos, inv_mul_cancel_left₀ hΓ] at h
  refine h.congr_on measurableSet_cone fun Y hY => ?_
  rw [vectorPower_const, riesz_def, sub_eq_add_neg, detPow_add ((mem_cone Y).mp hY).det_pos.ne']
  ring

/-- The left Kober integral acts diagonally on determinant powers. -/
theorem kober_left_integral (ha : GammaConvergent m a)
    (hv : GammaConvergent m (u + s + dimDivRank m)) (hx : X.PosDef) :
    HasIntegralOn (interval X)
      (fun Y => detPow X (-u - a) * detPow Y u * riesz a (X - Y) * detPow Y s)
      (coneGamma m (u + s + dimDivRank m) / coneGamma m (u + s + dimDivRank m + a) *
        detPow X s) := by
  sorry

/-- The right Kober integral acts diagonally on determinant powers. -/
theorem kober_right_integral (ha : GammaConvergent m a) (hv : GammaConvergent m (u - s))
    (hx : X.PosDef) :
    HasIntegralOn {Y : SymMatrix m | ((Y : Mat m) - X).PosDef}
      (fun Y => detPow X u * detPow Y (-u - a) * riesz a (Y - X) * detPow Y s)
      (coneGamma m (u - s) / coneGamma m (u - s + a) * detPow X s) := by
  sorry

end SFMAT
