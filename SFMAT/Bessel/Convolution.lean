module

public import SFMAT.Bessel.Basic
public import SFMAT.Hypergeometric.Basic
public import Mathlib.MeasureTheory.Measure.Prod

/-!
# Bessel products and the Bessel convolution

## Main results

* `SFMAT.ballVolume_univ_pos` and `SFMAT.ballVolume_univ_lt_top`: the weighted ball has finite
  positive mass for `m - 1 / 2 < b`, so `SFMAT.ballLaw m b` is a probability measure.
* `SFMAT.bessel_product`: a product of two normalized Bessel functions is the average of one
  Bessel function over the random contraction.
* `SFMAT.map_besselSum_assoc`: the random sum of radii is associative in law.

## References

* Rösler, *Bessel convolutions on matrix cones*.
-/

public noncomputable section

namespace SFMAT

open Matrix MeasureTheory

variable {m : ℕ} {b : ℝ} {R S T : Mat m}

/-- The weighted ball has positive mass. -/
theorem ballVolume_univ_pos (hb : (m : ℝ) - 1 / 2 < b) : 0 < ballVolume m b Set.univ := by
  sorry

/-- The weighted ball has finite mass in the parameter range `m - 1 / 2 < b`. -/
theorem ballVolume_univ_lt_top (hb : (m : ℝ) - 1 / 2 < b) : ballVolume m b Set.univ < ⊤ := by
  sorry

/-- A product of normalized Bessel functions is an average over the random contraction. -/
theorem bessel_product (hb : (m : ℝ) - 1 / 2 < b) (hr : R.PosSemidef) (hs : S.PosSemidef) :
    HasIntegral (ballLaw m b) (fun V => besselJ b (R ^ 2 + S ^ 2 + R * V * S + S * Vᵀ * R))
      (besselJ b (R ^ 2) * besselJ b (S ^ 2)) := by
  sorry

/-- The random sum of radii with independent contractions is associative in law. -/
theorem map_besselSum_assoc (hb : (m : ℝ) - 1 / 2 < b)
    (hr : R.PosSemidef) (hs : S.PosSemidef) (ht : T.PosSemidef) :
    ((ballLaw m b).prod (ballLaw m b)).map (fun p => besselSum (besselSum R S p.1) T p.2) =
      ((ballLaw m b).prod (ballLaw m b)).map (fun p => besselSum R (besselSum S T p.1) p.2) := by
  sorry

end SFMAT
