module

public import SFMAT.Cone.Basic
public import Mathlib.MeasureTheory.Constructions.Pi

/-!
# Andréief's identity

## Main results

* `SFMAT.integral_det_mul_det`: the integral of a product of two determinants
  `det (fᵢ(xⱼ)) det (gᵢ(xⱼ))` over `m` independent variables is `m!` times the determinant of the
  moments `∫ fᵢ gⱼ`.

## References

* Andréief, *Note sur une relation entre les intégrales définies des produits des fonctions*.
-/

public noncomputable section

namespace SFMAT

open MeasureTheory

/-- Andréief's identity with complex entries and integrable pairwise products. -/
theorem integral_det_mul_det {m : ℕ} {E : Type*} [MeasurableSpace E]
    (μ : Measure E) [SigmaFinite μ] (f g : Fin m → E → ℂ)
    (hfg : ∀ i j, Integrable (fun x => f i x * g j x) μ) :
    HasIntegral (Measure.pi (fun _ : Fin m => μ))
      (fun x => (Matrix.of fun i j => f i (x j)).det * (Matrix.of fun i j => g i (x j)).det)
      (m.factorial * (Matrix.of fun i j => ∫ x, f i x * g j x ∂μ).det) := by
  sorry

end SFMAT
