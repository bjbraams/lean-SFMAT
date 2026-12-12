module

public import SFMAT.Basic.Frames
public import SFMAT.Basic.Series
public import SFMAT.Basic.Kernels

/-!
# Fourier integrals on frames and rectangular spaces

The Fourier phase uses angular frequency and the Bessel argument carries a
factor of one quarter (Herz, Bessel functions of matrix argument).
-/

public noncomputable section

namespace SFMAT

open Matrix MeasureTheory

variable {l m : ℕ} [NeZero m]

/-- The characteristic function of a uniform frame is a normalized Bessel kernel. -/
theorem stiefel_fourier (h : m ≤ l) (A : Rect l m) :
    Eval (orthogonalHaar l)
      (fun U => Complex.exp (Complex.I * (Aᵀ * frame h U).trace))
      (besselJ (l / 2 : ℂ) ((1 / 4 : ℝ) • gram A)) := by
  sorry

/-- The real exponential moment gives the frame normalizing constant. -/
theorem stiefel_exp (h : m ≤ l) (A : Rect l m) :
    Eval (orthogonalHaar l) (fun U => etr (Aᵀ * frame h U))
      (besselJ (l / 2 : ℂ) (-((1 / 4 : ℝ) • gram A))) := by
  sorry

/-- The radial Fourier integral and the cone integral converge with a common value. -/
theorem fourier_gram (h : m ≤ l) (f : Mat m → ℂ)
    (hf : Integrable (fun A => f (gram A)) (rectVolume l m)) (B : Rect l m) :
    ∃ z, Eval (rectVolume l m)
      (fun A => f (gram A) * Complex.exp (-Complex.I * (Aᵀ * B).trace)) z ∧
      EvalOn (cone m) (fun X => (Real.pi : ℂ) ^ ((l : ℂ) * m / 2) * f X *
        besselJ (l / 2 : ℂ) (sand X ((1 / 4 : ℝ) • gram B)) * riesz (l / 2 : ℂ) X) z := by
  sorry

end SFMAT
