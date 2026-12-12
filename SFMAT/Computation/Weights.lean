module

public import SFMAT.Basic.Parameters
import SFMAT.Spherical.Factorials

/-!
# Box updates for hypergeometric coefficients

Multiplying by the new factors avoids division by a vanishing numerator
(Koev and Edelman, The efficient evaluation of the hypergeometric function
of a matrix argument).
-/

public noncomputable section

namespace SFMAT

/-- A row extension multiplies a coefficient by a quotient of linear products.
The identity also holds for totalized quotients at exceptional parameters. -/
theorem weight_addBox {m : ℕ} (θ : ℂ) (A B : List ℂ) (κ : Fin m → ℕ) (i : Fin m) :
    weight θ A B (Function.update κ i (κ i + 1)) = weight θ A B κ *
      ((A.map fun a => a - θ * i.val + κ i).prod /
        (B.map fun b => b - θ * i.val + κ i).prod) := by
  simp only [weight_def, shifted_addBox, List.prod_map_mul, div_mul_div_comm]

end SFMAT
