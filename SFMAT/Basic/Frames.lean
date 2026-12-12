module

public import SFMAT.Basic.Cone

/-!
# Rectangular coordinates and invariant frames

A Haar orthogonal matrix gives a uniform frame by selecting its first columns
(Muirhead, Aspects of Multivariate Statistical Theory, Chapter 2).
-/

public noncomputable section

namespace SFMAT

open MeasureTheory Matrix

variable {l m : ℕ}

/-- Rectangular real matrices with l rows and m columns. -/
abbrev Rect (l m : ℕ) := Matrix (Fin l) (Fin m) ℝ

/-- Product Lebesgue measure in rectangular coordinates. -/
def rectVolume (l m : ℕ) : Measure (Rect l m) :=
  Measure.map (fun x : Fin l → Fin m → ℝ => Matrix.of x) volume

/-- Push coordinate volume forward by the matrix constructor. -/
theorem rectVolume_def (l m : ℕ) :
    rectVolume l m =
      Measure.map (fun x : Fin l → Fin m → ℝ => Matrix.of x) volume := by
  unfold rectVolume
  rfl

/-- Frame formed from the first m columns of an orthogonal matrix of size l. -/
def frame (h : m ≤ l) (U : orthogonalGroup (Fin l) ℝ) : Rect l m :=
  (U : Mat l).submatrix id (Fin.castLE h)

/-- The row index is unchanged and the column index uses the initial inclusion. -/
theorem frame_def (h : m ≤ l) (U : orthogonalGroup (Fin l) ℝ) :
    frame h U =
      (U : Mat l).submatrix id (Fin.castLE h) := by
  unfold frame
  rfl

/-- Gram matrix of the columns. -/
def gram (A : Rect l m) : Mat m := Aᵀ * A

/-- The Gram matrix multiplies the transpose by the original matrix. -/
theorem gram_def (A : Rect l m) :
    gram A =
      Aᵀ * A := by
  unfold gram
  rfl

/-- The selected columns form an orthonormal system. -/
theorem gram_frame (h : m ≤ l) (U : orthogonalGroup (Fin l) ℝ) :
    gram (frame h U) = 1 := by
  rw [gram_def, frame_def, transpose_submatrix, ← submatrix_mul _ _ _ _ _ Function.bijective_id,
    (mem_orthogonalGroup_iff' (Fin l) ℝ).mp U.property,
    submatrix_one _ (Fin.castLE_injective h)]

end SFMAT
