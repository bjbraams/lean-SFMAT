module

public import SFMAT.Basic.Cone

/-!
# Change of variables under inversion

The exponent in the coordinate Jacobian is twice the dimension divided by rank
(Muirhead, Aspects of Multivariate Statistical Theory, Chapter 2).
-/

public noncomputable section

namespace SFMAT

variable {m : ℕ} [NeZero m]

/-- Inversion on the cone preserves integrals with the inverse determinant Jacobian. -/
theorem eval_inversion {f : Mat m → ℂ} {z : ℂ} (hf : EvalOn (cone m) f z) :
    EvalOn (cone m) (fun X => f X⁻¹ * detPow X (-(2 * halfDim m))) z := by
  sorry

end SFMAT
