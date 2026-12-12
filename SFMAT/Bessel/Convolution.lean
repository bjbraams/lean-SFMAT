module

public import SFMAT.Basic.Frames
public import SFMAT.Basic.Series

/-!
# Bessel products and convolution on the closed cone

The random contraction model uses Lebesgue measure on the full real matrix ball
(Rösler, Bessel convolutions on matrix cones).
-/

public noncomputable section

namespace SFMAT

open Matrix MeasureTheory
open scoped MatrixOrder

variable {m : ℕ}

/-- Determinant-weighted volume on the open matrix ball, before normalization. -/
def ballVolume (m : ℕ) (b : ℝ) : Measure (Mat m) :=
  ((rectVolume m m).restrict {V | (1 - gram V).PosDef}).withDensity fun V =>
    ENNReal.ofReal ((1 - gram V).det ^ (b - ((m : ℝ) + 1 / 2)))

/-- The density exponent in the real case is b minus the rank minus one half. -/
theorem ballVolume_def (m : ℕ) (b : ℝ) :
    ballVolume m b =
      ((rectVolume m m).restrict {V | (1 - gram V).PosDef}).withDensity fun V =>
        ENNReal.ofReal ((1 - gram V).det ^ (b - ((m : ℝ) + 1 / 2))) := by
  unfold ballVolume
  rfl

/-- Law of the contraction for a real Bessel parameter above the ball threshold. -/
def ballLaw (m : ℕ) (b : ℝ) : Measure (Mat m) :=
  (ballVolume m b Set.univ)⁻¹ • ballVolume m b

/-- Normalize the weighted volume by its total mass. -/
theorem ballLaw_def (m : ℕ) (b : ℝ) :
    ballLaw m b =
      (ballVolume m b Set.univ)⁻¹ • ballVolume m b := by
  unfold ballLaw
  rfl

/-- Positive square root giving a random sum of two positive semidefinite radii. -/
def besselSum (R S V : Mat m) : Mat m :=
  CFC.sqrt (R ^ 2 + S ^ 2 + R * V * S + S * Vᵀ * R)

/-- The cross terms are transposes for symmetric radii. -/
theorem besselSum_def (R S V : Mat m) :
    besselSum R S V =
      CFC.sqrt (R ^ 2 + S ^ 2 + R * V * S + S * Vᵀ * R) := by
  unfold besselSum
  rfl

variable [NeZero m] {b : ℝ} {R S T : Mat m}

/-- The weighted ball has finite nonzero mass in the open parameter range. -/
theorem ballVolume_mass (hb : (m : ℝ) - 1 / 2 < b) :
    0 < ballVolume m b Set.univ ∧ ballVolume m b Set.univ < ⊤ := by
  sorry

/-- Bessel products are averages over a random contraction. -/
theorem bessel_product (hb : (m : ℝ) - 1 / 2 < b) (hr : R.PosSemidef) (hs : S.PosSemidef) :
    Eval (ballLaw m b) (fun V => besselJ b (R ^ 2 + S ^ 2 + R * V * S + S * Vᵀ * R))
      (besselJ b (R ^ 2) * besselJ b (S ^ 2)) := by
  sorry

/-- Associativity on point masses as equality of the two laws using independent draws. -/
theorem besselConv_assoc (hb : (m : ℝ) - 1 / 2 < b)
    (hr : R.PosSemidef) (hs : S.PosSemidef) (ht : T.PosSemidef) :
    let μ := (ballLaw m b).prod (ballLaw m b)
    μ.map (fun p => besselSum (besselSum R S p.1) T p.2) =
      μ.map (fun p => besselSum R (besselSum S T p.1) p.2) := by
  sorry

end SFMAT
