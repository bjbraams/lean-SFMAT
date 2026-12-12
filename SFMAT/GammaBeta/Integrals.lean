module

public import SFMAT.Basic.Cone
public import SFMAT.Basic.Gamma

/-!
# Gamma and both beta integrals

The integrals use the real cone and complex parameters (DLMF §35.3).
-/

public noncomputable section

namespace SFMAT

variable {m : ℕ} [NeZero m] {a b : ℂ}

/-- The exponentially damped determinant power integrates to the gamma product. -/
theorem gamma_integral (ha : Good m a) :
    EvalOn (cone m) (fun X => etr (-X) * detPow X (a - halfDim m)) (gamma m a) := by
  sorry

/-- Euler's beta integral on the matrix unit interval. -/
theorem beta_integral (ha : Good m a) (hb : Good m b) :
    EvalOn (interval (1 : Mat m))
      (fun X => detPow X (a - halfDim m) * detPow (1 - X) (b - halfDim m)) (beta m a b) := by
  sorry

/-- The beta integral of the second kind on the full positive cone. -/
theorem betaPrime_integral (ha : Good m a) (hb : Good m b) :
    EvalOn (cone m) (fun X => detPow X (a - halfDim m) * detPow (1 + X) (-(a + b)))
      (beta m a b) := by
  sorry

end SFMAT
