module

public import SFMAT.Basic.Series
public import SFMAT.Basic.Kernels

/-!
# Hankel transform in the Riesz Hilbert space

The transform extends the integral on continuous compactly supported functions
(Herz, Bessel functions of matrix argument).
-/

public noncomputable section

namespace SFMAT

open MeasureTheory

variable {m : ℕ}

/-- Positive Riesz measure in the real density range, extended by zero off the cone. -/
def rieszMeasure (m : ℕ) (b : ℝ) : Measure (SymMatrix m) :=
  ((TauCeti.symmetricLebesgue m).restrict (cone m)).withDensity fun X =>
    ENNReal.ofReal (riesz b (X : Mat m)).re

/-- Use the real part of the normalized density on positive matrices. -/
theorem rieszMeasure_def (m : ℕ) (b : ℝ) :
    rieszMeasure m b =
      ((TauCeti.symmetricLebesgue m).restrict (cone m)).withDensity fun X =>
        ENNReal.ofReal (riesz b (X : Mat m)).re := by
  unfold rieszMeasure
  rfl

/-- Square integrable complex functions for the positive Riesz measure. -/
abbrev ConeL2 (m : ℕ) (b : ℝ) := Lp ℂ 2 (rieszMeasure m b)

/-- A unitary involution represents the Hankel integral on compactly supported
continuous functions with support inside the cone. -/
theorem exists_hankel [NeZero m] {b : ℝ} (hb : (m : ℝ) < b) :
    ∃ U : ConeL2 m b ≃ₗᵢ[ℂ] ConeL2 m b, Function.Involutive U ∧
      ∀ f : SymMatrix m → ℂ, Continuous f → HasCompactSupport f → tsupport f ⊆ cone m →
        ∃ hf : MemLp f 2 (rieszMeasure m b),
          ∀ᵐ (Y : SymMatrix m) ∂rieszMeasure m b,
            Eval (rieszMeasure m b) (fun X => besselJ b (sand (X : Mat m) Y) * f X)
              (U (hf.toLp f) Y) := by
  sorry

end SFMAT
