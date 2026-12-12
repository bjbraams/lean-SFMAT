module

public import SFMAT.Basic.Parameters
import SFMAT.Spherical.Factorials

/-!
# Cancellation of equal parameters

A common parameter may be cancelled off its row poles (DLMF §35.7).
-/

public noncomputable section

namespace SFMAT

variable {m : ℕ}

/-- Cancelling an admissible common parameter preserves every coefficient,
including coefficients that vanish because of an upper parameter. -/
theorem weight_cancel {θ c : ℂ} (A B : List ℂ) (hc : Regular m θ [c]) (κ : Fin m → ℕ) :
    weight θ (c :: A) (c :: B) κ = weight θ A B κ := by
  rw [weight_def, weight_def, List.map_cons, List.map_cons, List.prod_cons, List.prod_cons]
  exact mul_div_mul_left _ _ (hc.shifted_ne_zero (List.mem_singleton_self c) κ)

end SFMAT
