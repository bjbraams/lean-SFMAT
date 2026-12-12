module

public import SFMAT.Cone.Basic

/-!
# Rectangular matrices and orthonormal frames

## Main definitions

* `SFMAT.Rect l m`: real `l × m` matrices.
* `SFMAT.rectVolume l m`: Lebesgue measure in the `l m` entries.
* `SFMAT.frame h U`: the first `m` columns of an orthogonal `l × l` matrix `U`, for `m ≤ l`.
  Under Haar probability on `U` it is a uniformly distributed orthonormal frame.
* `SFMAT.gram A = Aᵀ A`: the Gram matrix of the columns.

## Main results

* `SFMAT.gram_frame`: the columns of a frame are orthonormal.

## References

* Muirhead, *Aspects of Multivariate Statistical Theory*, Chapter 2.
-/

public noncomputable section

namespace SFMAT

open MeasureTheory Matrix

variable {l m : ℕ}

/-- Real matrices with `l` rows and `m` columns. -/
abbrev Rect (l m : ℕ) := Matrix (Fin l) (Fin m) ℝ

/-- Lebesgue measure on `l × m` matrices, the product measure in the entries. -/
def rectVolume (l m : ℕ) : Measure (Rect l m) :=
  Measure.map (fun x : Fin l → Fin m → ℝ => Matrix.of x) volume

/-- The defining formula of `rectVolume`. -/
theorem rectVolume_def (l m : ℕ) :
    rectVolume l m = Measure.map (fun x : Fin l → Fin m → ℝ => Matrix.of x) volume := (rfl)

/-- The frame formed by the first `m` columns of an orthogonal matrix of size `l`. -/
def frame (h : m ≤ l) (U : orthogonalGroup (Fin l) ℝ) : Rect l m :=
  (U : Mat l).submatrix id (Fin.castLE h)

/-- The defining formula of `frame`. -/
theorem frame_def (h : m ≤ l) (U : orthogonalGroup (Fin l) ℝ) :
    frame h U = (U : Mat l).submatrix id (Fin.castLE h) := (rfl)

/-- The Gram matrix `Aᵀ A` of the columns of `A`. -/
def gram (A : Rect l m) : Mat m := Aᵀ * A

/-- The defining formula of `gram`. -/
theorem gram_def (A : Rect l m) : gram A = Aᵀ * A := (rfl)

/-- The columns of a frame are orthonormal. -/
theorem gram_frame (h : m ≤ l) (U : orthogonalGroup (Fin l) ℝ) :
    gram (frame h U) = 1 := by
  rw [gram_def, frame_def, transpose_submatrix, ← submatrix_mul _ _ _ _ _ Function.bijective_id,
    (mem_orthogonalGroup_iff' (Fin l) ℝ).mp U.property,
    submatrix_one _ (Fin.castLE_injective h)]

end SFMAT
