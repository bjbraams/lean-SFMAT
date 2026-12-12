module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Complex.Basic

/-!
# Radial differential operators

Partial derivatives in the eigenvalues and the pair interaction in the
Muirhead systems (DLMF §§35.5–35.7).
-/

public noncomputable section

namespace SFMAT

variable {m : ℕ}

/-- Partial derivative in one real spectral coordinate. -/
def radialD (f : (Fin m → ℝ) → ℂ) (i : Fin m) (x : Fin m → ℝ) : ℂ :=
  deriv (fun t : ℝ => f (Function.update x i t)) (x i)

/-- Vary only the selected coordinate in the derivative. -/
theorem radialD_def (f : (Fin m → ℝ) → ℂ) (i : Fin m) (x : Fin m → ℝ) :
    radialD f i x =
      deriv (fun t : ℝ => f (Function.update x i t)) (x i) := by
  unfold radialD
  rfl

/-- The interaction at a simple spectrum for the real cone, with multiplicity one. -/
def interaction (p : ℂ → ℂ) (f : (Fin m → ℝ) → ℂ) (i : Fin m) (x : Fin m → ℝ) : ℂ :=
  (1 / 2 : ℂ) * ∑ j ∈ Finset.univ.erase i,
    (p (x i) * radialD f i x - p (x j) * radialD f j x) / ((x i : ℂ) - x j)

/-- The divided differences omit the diagonal index. -/
theorem interaction_def (p : ℂ → ℂ) (f : (Fin m → ℝ) → ℂ) (i : Fin m) (x : Fin m → ℝ) :
    interaction p f i x =
      (1 / 2 : ℂ) * ∑ j ∈ Finset.univ.erase i,
        (p (x i) * radialD f i x - p (x j) * radialD f j x) / ((x i : ℂ) - x j) := by
  unfold interaction
  rfl

end SFMAT
