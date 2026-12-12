module

public import SFMAT.Basic.Vandermonde
public import SFMAT.Cone.Basic
public import Mathlib.LinearAlgebra.UnitaryGroup

/-!
# The Harish-Chandra–Itzykson–Zuber integral

## Main results

* `SFMAT.hasIntegral_exp_trace_unitary`: the integral of `exp (t tr (diag(x) U diag(y) Uᴴ))` over
  the unitary group with Haar probability, for simple spectra `x`, `y` and `t ≠ 0`.

## References

* Itzykson and Zuber, *The planar approximation II*.
-/

public noncomputable section

namespace SFMAT

open Matrix MeasureTheory

/-- The Harish-Chandra–Itzykson–Zuber integral for simple spectra and a nonzero real scale. -/
theorem hasIntegral_exp_trace_unitary {m : ℕ} (μ : Measure (unitaryGroup (Fin m) ℂ))
    [IsProbabilityMeasure μ] [Measure.IsMulLeftInvariant μ]
    (x y : Fin m → ℝ) (hx : Function.Injective x) (hy : Function.Injective y)
    {t : ℝ} (ht : t ≠ 0) :
    HasIntegral μ (fun U => Complex.exp (t * (diagonal (fun i => (x i : ℂ)) *
        (U : Matrix (Fin m) (Fin m) ℂ) * diagonal (fun i => (y i : ℂ)) *
        (U : Matrix (Fin m) (Fin m) ℂ)ᴴ).trace))
      ((∏ j : Fin m, (j.val.factorial : ℂ)) / (t : ℂ) ^ m.choose 2 *
        (Matrix.of fun i j => Complex.exp (t * x i * y j : ℂ)).det /
          ((vandermonde x : ℂ) * vandermonde y)) := by
  sorry

end SFMAT
