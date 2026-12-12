module

public import SFMAT.Basic.Zonal
public import SFMAT.Basic.Gamma

/-!
# Generalized powers and spherical means

The gamma product and principal powers use half-step shifts for the real cone
(Faraut and Korányi, Analysis on Symmetric Cones, Chapters VI and VII).
-/

public noncomputable section

namespace SFMAT

open MeasureTheory Matrix

variable {m : ℕ}

/-- Vector power on the cone with the final exponent followed by zero. -/
def vectorPower (s : Fin m → ℂ) (X : Mat m) : ℂ :=
  ∏ i, (minor X i : ℂ) ^ (s i - if h : i.val + 1 < m then s ⟨i.val + 1, h⟩ else 0)

/-- Each minor is raised to a successive difference of exponents. -/
theorem vectorPower_def (s : Fin m → ℂ) (X : Mat m) :
    vectorPower s X =
      ∏ i, (minor X i : ℂ) ^ (s i - if h : i.val + 1 < m then s ⟨i.val + 1, h⟩ else 0) := by
  unfold vectorPower
  rfl

/-- Gamma product of the cone for a vector exponent. -/
def gammaVec (s : Fin m → ℂ) : ℂ :=
  ∏ i, (Real.pi : ℂ) ^ ((i.val : ℂ) / 2) * Complex.Gamma (s i - i.val / 2)

/-- Each coordinate supplies one shifted Euler gamma factor. -/
theorem gammaVec_def (s : Fin m → ℂ) :
    gammaVec s =
      ∏ i, (Real.pi : ℂ) ^ ((i.val : ℂ) / 2) * Complex.Gamma (s i - i.val / 2) := by
  unfold gammaVec
  rfl

/-- A constant exponent recovers the scalar-parameter gamma product. -/
theorem gammaVec_const (m : ℕ) (a : ℂ) : gammaVec (fun _ : Fin m => a) = gamma m a := by
  rw [gammaVec_def, gamma_def]

/-- Orthogonal mean of a generalized power on the positive cone. -/
def sphericalMean (s : Fin m → ℂ) (X : Mat m) : ℂ :=
  ∫ U, vectorPower s ((U : Mat m) * X * (U : Mat m)ᵀ) ∂orthogonalHaar m

/-- The average uses normalized Haar measure. -/
theorem sphericalMean_def (s : Fin m → ℂ) (X : Mat m) :
    sphericalMean s X =
      ∫ U, vectorPower s ((U : Mat m) * X * (U : Mat m)ᵀ) ∂orthogonalHaar m := by
  unfold sphericalMean
  rfl

end SFMAT
