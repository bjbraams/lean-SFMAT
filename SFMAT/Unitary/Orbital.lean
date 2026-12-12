module

public import SFMAT.Integration.Spectral

/-!
# Harish-Chandra–Itzykson–Zuber integral

Haar probability fixes the constant in the unitary orbital integral.
-/

public noncomputable section

namespace SFMAT

open Matrix MeasureTheory

/-- The unitary exponential integral for distinct spectra and a nonzero real scale. -/
theorem unitary_exp {m : ℕ} [NeZero m] (μ : Measure (unitaryGroup (Fin m) ℂ))
    [IsProbabilityMeasure μ] [Measure.IsMulLeftInvariant μ]
    (x y : Fin m → ℝ) (hx : Function.Injective x) (hy : Function.Injective y)
    {t : ℝ} (ht : t ≠ 0) :
    Eval μ (fun U =>
      let V : Matrix (Fin m) (Fin m) ℂ := U
      Complex.exp (t * (diagonal (fun i => (x i : ℂ)) * V *
        diagonal (fun i => (y i : ℂ)) * Vᴴ).trace))
      ((∏ j : Fin m, (j.val.factorial : ℂ)) / (t : ℂ) ^ (m * (m - 1) / 2) *
        (Matrix.of fun i j => Complex.exp (t * x i * y j : ℂ)).det /
          ((vandermonde x : ℂ) * vandermonde y)) := by
  sorry

end SFMAT
