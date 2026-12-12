module

public import SFMAT.Basic.Frames
public import SFMAT.Cone.Basic
public import Mathlib.MeasureTheory.Measure.WithDensity

/-!
# Bessel functions of the second kind and the random contraction model

## Main definitions

* `SFMAT.besselK ν X = ∫_{T > 0} etr (-T - X T⁻¹) (det T) ^ (ν - p) dT`, with `p = (m + 1) / 2`:
  the Bessel function of the second kind of Herz. The integral converges absolutely for positive
  definite `X` and every order.
* `SFMAT.ballVolume m b` and `SFMAT.ballLaw m b`: the measure on the open ball of contractions
  `V` with density `det (1 - VᵀV) ^ (b - (m + 1 / 2))`, and its normalization.
* `SFMAT.besselSum R S V = (R² + S² + RVS + SVᵀR) ^ (1 / 2)`: the random sum of two radii.

## References

* Herz, *Bessel functions of matrix argument*; Rösler, *Bessel convolutions on matrix cones*.
-/

public noncomputable section

namespace SFMAT

open MeasureTheory Matrix
open scoped MatrixOrder

variable {m : ℕ}

/-- The Bessel function of the second kind of order `ν`, by its integral over the cone (Herz). -/
def besselK (ν : ℂ) (X : Mat m) : ℂ :=
  coneIntegral fun T => etr (-T - X * T⁻¹) * detPow T (ν - dimDivRank m)

/-- The defining formula of `besselK`. -/
theorem besselK_def (ν : ℂ) (X : Mat m) :
    besselK ν X = coneIntegral fun T => etr (-T - X * T⁻¹) * detPow T (ν - dimDivRank m) := (rfl)

/-- The measure on the open ball of contractions with density
`det (1 - VᵀV) ^ (b - (m + 1 / 2))`, before normalization (Rösler). -/
def ballVolume (m : ℕ) (b : ℝ) : Measure (Mat m) :=
  ((rectVolume m m).restrict {V | (1 - gram V).PosDef}).withDensity fun V =>
    ENNReal.ofReal ((1 - gram V).det ^ (b - ((m : ℝ) + 1 / 2)))

/-- The defining formula of `ballVolume`. -/
theorem ballVolume_def (m : ℕ) (b : ℝ) :
    ballVolume m b =
      ((rectVolume m m).restrict {V | (1 - gram V).PosDef}).withDensity fun V =>
        ENNReal.ofReal ((1 - gram V).det ^ (b - ((m : ℝ) + 1 / 2))) := (rfl)

/-- The law of the random contraction: `ballVolume` normalized by its total mass, which is
finite and positive for `m - 1 / 2 < b`. -/
def ballLaw (m : ℕ) (b : ℝ) : Measure (Mat m) :=
  (ballVolume m b Set.univ)⁻¹ • ballVolume m b

/-- The defining formula of `ballLaw`. -/
theorem ballLaw_def (m : ℕ) (b : ℝ) : ballLaw m b = (ballVolume m b Set.univ)⁻¹ • ballVolume m b :=
  (rfl)

/-- The positive square root `(R² + S² + RVS + SVᵀR) ^ (1 / 2)`: the sum of the radii `R` and `S`
in the Bessel convolution with contraction `V`. -/
def besselSum (R S V : Mat m) : Mat m :=
  CFC.sqrt (R ^ 2 + S ^ 2 + R * V * S + S * Vᵀ * R)

/-- The defining formula of `besselSum`. -/
theorem besselSum_def (R S V : Mat m) :
    besselSum R S V = CFC.sqrt (R ^ 2 + S ^ 2 + R * V * S + S * Vᵀ * R) := (rfl)

end SFMAT
