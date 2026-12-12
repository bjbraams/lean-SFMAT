module

public import SFMAT.Basic.Parameters
import Mathlib.Algebra.BigOperators.GroupWithZero.Finset

/-!
# Box recurrence for generalized factorials

The row product of DLMF §35.4 admits arbitrary shifts.
-/

public noncomputable section

namespace SFMAT

open Finset

variable {m : ℕ}

/-- Adding a box multiplies the factorial by its shifted content, including at zeros. -/
theorem shifted_addBox (θ a : ℂ) (κ : Fin m → ℕ) (i : Fin m) :
    shifted θ a (Function.update κ i (κ i + 1)) =
      shifted θ a κ * (a - θ * i.val + κ i) := by
  rw [shifted_def, shifted_def]
  rw [← mul_prod_erase _ _ (mem_univ i), ← mul_prod_erase _ (fun t =>
    ∏ j ∈ range (κ t), (a - θ * t.val + j)) (mem_univ i)]
  rw [Function.update_self, prod_range_succ, mul_right_comm]
  congr 2
  apply prod_congr rfl
  intro t ht
  rw [Function.update_of_ne (mem_erase.mp ht).1]

/-- Every shape factorial of an admissible lower parameter is nonzero. -/
theorem Regular.shifted_ne_zero {θ b : ℂ} {B : List ℂ} (h : Regular m θ B)
    (hb : b ∈ B) (κ : Fin m → ℕ) : shifted θ b κ ≠ 0 := by
  rw [shifted_def]
  exact prod_ne_zero_iff.mpr fun i _ => prod_ne_zero_iff.mpr fun j _ =>
    (Regular_iff ..).mp h b hb i j

end SFMAT
