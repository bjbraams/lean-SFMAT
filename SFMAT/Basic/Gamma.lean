module

public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.Analysis.SpecialFunctions.Gamma.Beta

/-!
# Complex multivariate gamma and beta factors

The shifts are half-integers for real symmetric matrices (DLMF §35.3).
Every factor is nonzero when its real part is positive.
-/

public noncomputable section

namespace SFMAT

/-- Product formula for the complex gamma factor of the real cone. -/
def gamma (m : ℕ) (a : ℂ) : ℂ :=
  ∏ i : Fin m, (Real.pi : ℂ) ^ ((i.val : ℂ) / 2) * Complex.Gamma (a - i.val / 2)

/-- The gamma product has one half-step shift per row. -/
theorem gamma_def (m : ℕ) (a : ℂ) :
    gamma m a =
      ∏ i : Fin m, (Real.pi : ℂ) ^ ((i.val : ℂ) / 2) * Complex.Gamma (a - i.val / 2) := by
  unfold gamma
  rfl

/-- Rank one recovers Euler's gamma function. -/
@[simp] theorem gamma_one (a : ℂ) : gamma 1 a = Complex.Gamma a := by
  simp [gamma]

/-- Each half-step argument in the positive half-plane makes the product nonzero. -/
theorem gamma_ne_zero_of_re {m : ℕ} {a : ℂ}
    (ha : ∀ i : Fin m, 0 < (a - (i.val : ℂ) / 2).re) : gamma m a ≠ 0 := by
  rw [gamma_def]
  refine Finset.prod_ne_zero_iff.mpr fun i _ => mul_ne_zero ?_ ?_
  · exact Complex.cpow_ne_zero_iff.mpr
      (Or.inl (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero))
  · exact Complex.Gamma_ne_zero_of_re_pos (ha i)

/-- Beta factor of the real cone. -/
def beta (m : ℕ) (a b : ℂ) : ℂ := gamma m a * gamma m b / gamma m (a + b)

/-- The beta factor is a quotient of three gamma factors. -/
theorem beta_def (m : ℕ) (a b : ℂ) :
    beta m a b =
      gamma m a * gamma m b / gamma m (a + b) := by
  unfold beta
  rfl

/-- Swapping the two parameters preserves the beta factor. -/
theorem beta_comm (m : ℕ) (a b : ℂ) : beta m a b = beta m b a := by
  rw [beta, beta, mul_comm, add_comm a b]

end SFMAT
