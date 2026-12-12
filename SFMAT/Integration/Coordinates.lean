module

public import SFMAT.Integration.Basic
public import SFMAT.Basic.Frames
public import SFMAT.Basic.Orthogonal
public import SFMAT.GammaBeta.Basic

/-!
# Triangular and polar changes of variables

## Main results

* `SFMAT.hasIntegral_cholesky`: the change of variables `X = T Tᵀ` to lower triangular `T` with
  positive diagonal, with Jacobian `2 ^ m ∏ᵢ Tᵢᵢ ^ (m - i)`.
* `SFMAT.hasIntegralOn_polar`: polar coordinates `A = U X^(1/2)` for an `l × m` matrix, with a
  uniform frame `U` and the Gram matrix `X = AᵀA`.
* `SFMAT.hasIntegral_gaussian_gram`: the Gaussian integral of `etr (-(1 + S) AᵀA)` over `l × m`
  matrices, for every `l`.

## References

* Muirhead, *Aspects of Multivariate Statistical Theory*, Chapter 2.
-/

public noncomputable section

namespace SFMAT

open Matrix MeasureTheory
open scoped MatrixOrder

variable {m : ℕ}

/-- The Cholesky change of variables in an absolutely convergent cone integral. -/
theorem hasIntegral_cholesky {f : Mat m → ℂ} {z : ℂ} (hf : HasIntegralOn (cone m) f z) :
    HasIntegral (volume.restrict {t : TauCeti.upperTriangle m → ℝ | ∀ i, 0 < lowerOfCoords t i i})
      (fun t => f (lowerOfCoords t * (lowerOfCoords t)ᵀ) * 2 ^ m *
        ∏ i : Fin m, (lowerOfCoords t i i : ℂ) ^ (m - i.val)) z := by
  sorry

/-- Polar integration of an absolutely integrable function of a rectangular matrix: the inner
variable is a uniform frame and the radial variable is the Gram matrix. -/
theorem hasIntegralOn_polar {l : ℕ} (h : m ≤ l) {g : Rect l m → ℂ} {z : ℂ}
    (hg : HasIntegral (rectVolume l m) g z) :
    HasIntegralOn (cone m) (fun X =>
      (Real.pi : ℂ) ^ ((l : ℂ) * m / 2) * riesz (l / 2 : ℂ) X *
        ∫ U, g (frame h U * CFC.sqrt X) ∂orthogonalHaar l) z := by
  sorry

/-- The Gaussian integral over `l × m` matrices, for every number `l` of rows, including the
singular range `l < m`. -/
theorem hasIntegral_gaussian_gram (l : ℕ) {S : Mat m} (hs : S.PosSemidef) :
    HasIntegral (rectVolume l m) (fun A => etr (-((1 + S) * gram A)))
      ((Real.pi : ℂ) ^ ((l : ℂ) * m / 2) * detPow (1 + S) (-(l : ℂ) / 2)) := by
  sorry

end SFMAT
