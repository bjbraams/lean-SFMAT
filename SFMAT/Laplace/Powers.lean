module

public import SFMAT.Basic.Kernels

/-!
# Transforms of determinant powers

The Laplace transform and the two Kober multipliers use the cone gamma product
(Herz, Bessel functions of matrix argument).
-/

public noncomputable section

namespace SFMAT

variable {m : ℕ} [NeZero m] {a u s : ℂ} {X : Mat m}

/-- At a positive definite argument the Laplace transform of the Riesz density
is the reciprocal determinant power. -/
theorem laplace_riesz (ha : Good m a) (hx : X.PosDef) :
    EvalOn (cone m) (fun Y => etr (-(X * Y)) * riesz a Y) (detPow X (-a)) := by
  sorry

/-- The left Kober integral acts diagonally on powers with shifted exponent u+s+h. -/
theorem kober_left (ha : Good m a) (hv : Good m (u + s + halfDim m)) (hx : X.PosDef) :
    EvalOn (interval X)
      (fun Y => detPow X (-u - a) * detPow Y u * riesz a (X - Y) * detPow Y s)
      (gamma m (u + s + halfDim m) / gamma m (u + s + halfDim m + a) * detPow X s) := by
  sorry

/-- The right Kober integral uses the difference u-s of the exponents. -/
theorem kober_right (ha : Good m a) (hv : Good m (u - s)) (hx : X.PosDef) :
    EvalOn {Y : SymMatrix m | ((Y : Mat m) - X).PosDef}
      (fun Y => detPow X u * detPow Y (-u - a) * riesz a (Y - X) * detPow Y s)
      (gamma m (u - s) / gamma m (u - s + a) * detPow X s) := by
  sorry

end SFMAT
