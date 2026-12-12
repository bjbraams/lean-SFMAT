module

public import TauCeti.MeasureTheory.Measure.SymmetricMatrix.Basic
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic

/-!
# Coordinates and constants for changes of variables

## Main definitions

* `SFMAT.lowerOfCoords t`: the lower triangular matrix with entries `t (j, i)` on and below the
  diagonal, indexed by TauCeti's upper-triangle positions.
* `SFMAT.spectralConstant m`: the constant in the disintegration of the coordinate measure over
  unordered real spectra and Haar probability.

## References

* Muirhead, *Aspects of Multivariate Statistical Theory*, Chapters 2 and 3.
-/

public noncomputable section

namespace SFMAT

variable {m : ℕ}

/-- The lower triangular matrix with entry `t (j, i)` at position `(i, j)` for `j ≤ i`. -/
def lowerOfCoords (t : TauCeti.upperTriangle m → ℝ) : Matrix (Fin m) (Fin m) ℝ :=
  Matrix.of fun i j => if h : j ≤ i then t ⟨(j, i), h⟩ else 0

/-- The defining formula of `lowerOfCoords`. -/
theorem lowerOfCoords_def (t : TauCeti.upperTriangle m → ℝ) :
    lowerOfCoords t = Matrix.of fun i j => if h : j ≤ i then t ⟨(j, i), h⟩ else 0 := (rfl)

/-- The constant `∏ i, π ^ (i / 2) Γ(3 / 2) / Γ(1 + (i + 1) / 2)` of the spectral
disintegration for unordered eigenvalues and Haar probability (Muirhead, Chapter 3). -/
def spectralConstant (m : ℕ) : ℝ :=
  ∏ i : Fin m, Real.pi ^ ((i.val : ℝ) / 2) * Real.Gamma (3 / 2) /
    Real.Gamma (1 + ((i.val : ℝ) + 1) / 2)

/-- The defining formula of `spectralConstant`. -/
theorem spectralConstant_def (m : ℕ) :
    spectralConstant m =
      ∏ i : Fin m, Real.pi ^ ((i.val : ℝ) / 2) * Real.Gamma (3 / 2) /
        Real.Gamma (1 + ((i.val : ℝ) + 1) / 2) := (rfl)

end SFMAT
