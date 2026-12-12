module

public import SFMAT.Basic.Series
public import SFMAT.Basic.Kernels

/-!
# Laplace and Sonine integrals

The normalized Bessel kernel has value one at zero (Herz, Bessel functions
of matrix argument).
-/

public noncomputable section

namespace SFMAT

variable {m : ℕ} [NeZero m] {b u : ℂ} {S Y : Mat m}

/-- The Laplace transform exchanges a normalized Bessel kernel for an exponential. -/
theorem laplace_besselJ (hb : Good m b) (hs : S.PosDef) (hy : Y.PosSemidef) :
    EvalOn (cone m) (fun X => etr (-(S * X)) * besselJ b (sand X Y) * riesz b X)
      (detPow S (-b) * etr (-(S⁻¹ * Y))) := by
  sorry

/-- The Sonine integral raises the Bessel parameter by a beta average. -/
theorem sonine (hb : Good m b) (hu : Good m u) (hy : Y.PosSemidef) :
    EvalOn (interval (1 : Mat m)) (fun X => betaKernel b u X * besselJ b (sand X Y))
      (besselJ (b + u) Y) := by
  sorry

end SFMAT
