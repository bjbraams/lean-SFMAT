module

public import SFMAT.Basic.Cone

/-!
# Andréief's determinant integral

The product of two alternating determinants integrates to a determinant
of pairwise moments.
-/

public noncomputable section

namespace SFMAT

open MeasureTheory

/-- Andréief's identity with complex entries and integrable pairwise products. -/
theorem integral_det_mul_det {m : ℕ} {E : Type*} [MeasurableSpace E]
    (μ : Measure E) [SigmaFinite μ] (f g : Fin m → E → ℂ)
    (hfg : ∀ i j, Integrable (fun x => f i x * g j x) μ) :
    Eval (Measure.pi (fun _ : Fin m => μ))
      (fun x => (Matrix.of fun i j => f i (x j)).det * (Matrix.of fun i j => g i (x j)).det)
      (m.factorial * (Matrix.of fun i j => ∫ x, f i x * g j x ∂μ).det) := by
  sorry

end SFMAT
