module

public import SFMAT.Basic.Frames
public import SFMAT.Basic.Kernels
public import SFMAT.Basic.Zonal

/-!
# Triangular and rectangular changes of variables

Coordinate Jacobians for the Cholesky and polar decompositions (Muirhead,
Aspects of Multivariate Statistical Theory, Chapter 2).
-/

public noncomputable section

namespace SFMAT

open Matrix MeasureTheory
open scoped MatrixOrder

variable {m : ℕ}

/-- Lower triangular matrix using the transposed upper-triangle indices. -/
def lower (t : TauCeti.upperTriangle m → ℝ) : Mat m :=
  Matrix.of fun i j => if h : j ≤ i then t ⟨(j, i), h⟩ else 0

/-- Entries above the diagonal vanish. -/
theorem lower_def (t : TauCeti.upperTriangle m → ℝ) :
    lower t =
      Matrix.of fun i j => if h : j ≤ i then t ⟨(j, i), h⟩ else 0 := by
  unfold lower
  rfl

variable [NeZero m]

/-- Cholesky substitution in an absolutely convergent cone integral. -/
theorem cholesky_change {f : Mat m → ℂ} {z : ℂ} (hf : EvalOn (cone m) f z) :
    Eval (volume.restrict {t : TauCeti.upperTriangle m → ℝ | ∀ i, 0 < lower t i i})
      (fun t => f (lower t * (lower t)ᵀ) * 2 ^ m *
        ∏ i : Fin m, (lower t i i : ℂ) ^ (m - i.val)) z := by
  sorry

/-- Polar integration of an absolutely integrable function of a rectangular matrix.
The inner variable is a uniform frame and the radial variable is the Gram matrix. -/
theorem polar_integral {l : ℕ} (h : m ≤ l) {g : Rect l m → ℂ} {z : ℂ}
    (hg : Eval (rectVolume l m) g z) :
    EvalOn (cone m) (fun X =>
      (Real.pi : ℂ) ^ ((l : ℂ) * m / 2) * riesz (l / 2 : ℂ) X *
        ∫ U, g (frame h U * CFC.sqrt X) ∂orthogonalHaar l) z := by
  sorry

/-- Gaussian rectangular coordinates of any row count give the discrete
half-integer Laplace transform, including the singular cases l below m. -/
theorem gaussian_gram_laplace (l : ℕ) {S : Mat m} (hs : S.PosSemidef) :
    Eval (rectVolume l m) (fun A => etr (-((1 + S) * gram A)))
      ((Real.pi : ℂ) ^ ((l : ℂ) * m / 2) * detPow (1 + S) (-(l : ℂ) / 2)) := by
  sorry

end SFMAT
