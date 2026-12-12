module

public import SFMAT.Basic.Zonal

/-!
# Translation of spherical polynomials

Binomial coefficients are the coordinates of the translate by the identity
in the spherical basis (Faraut and Korányi, Analysis on Symmetric Cones, Chapter XI).
-/

public noncomputable section

namespace SFMAT

variable {m : ℕ}

/-- All partitions contained in a diagram, including the empty diagram. -/
def subshapes (κ : Fin m → ℕ) : Finset (Fin m → ℕ) :=
  (Fintype.piFinset fun i => Finset.range (κ i + 1)).filter fun μ =>
    ∀ i j : Fin m, i ≤ j → μ j ≤ μ i

/-- The row bounds encode inclusion and the filter imposes decreasing order. -/
theorem subshapes_def (κ : Fin m → ℕ) :
    subshapes κ =
      (Fintype.piFinset fun i => Finset.range (κ i + 1)).filter fun μ =>
        ∀ i j : Fin m, i ≤ j → μ j ≤ μ i := by
  unfold subshapes
  rfl

/-- Synthesis of a finite spherical expansion on the symmetric subspace. -/
def synth (κ : Fin m → ℕ) (c : ↥(subshapes κ) → ℂ) (X : SymMatrix m) : ℂ :=
  ∑ μ : ↥(subshapes κ), c μ * spherical μ.val X

/-- The coefficient index carries its containment proof. -/
theorem synth_def (κ : Fin m → ℕ) (c : ↥(subshapes κ) → ℂ) (X : SymMatrix m) :
    synth κ c X =
      ∑ μ : ↥(subshapes κ), c μ * spherical μ.val X := by
  unfold synth
  rfl

/-- Coefficients of translation by the identity for a partition κ.
The inverse is evaluated on the translate in the range of synthesis. -/
def binomial (κ : Fin m → ℕ) : ↥(subshapes κ) → ℂ :=
  Function.invFun (synth κ) (fun X : SymMatrix m => spherical κ (1 + (X : Mat m)))

/-- Apply the inverse of synthesis to the translated spherical polynomial. -/
theorem binomial_def (κ : Fin m → ℕ) :
    binomial κ =
      Function.invFun (synth κ) (fun X : SymMatrix m => spherical κ (1 + (X : Mat m))) := by
  unfold binomial
  rfl

/-- Laguerre polynomial for a partition and real parameter in the gamma range. -/
def laguerre (b : ℝ) (κ : Fin m → ℕ) (X : Mat m) : ℂ :=
  shifted (1 / 2) b κ * ∑ μ : ↥(subshapes κ),
    binomial κ μ * (-1) ^ (∑ i, μ.val i) * spherical μ.val X / shifted (1 / 2) b μ.val

/-- The translation coefficients are weighted by signed factorial ratios. -/
theorem laguerre_def (b : ℝ) (κ : Fin m → ℕ) (X : Mat m) :
    laguerre b κ X =
      shifted (1 / 2) b κ * ∑ μ : ↥(subshapes κ),
        binomial κ μ * (-1) ^ (∑ i, μ.val i) * spherical μ.val X / shifted (1 / 2) b μ.val := by
  unfold laguerre
  rfl

end SFMAT
