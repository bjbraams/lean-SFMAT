module

public import SFMAT.Basic.Frames
public import SFMAT.Hypergeometric.Basic
public import SFMAT.GammaBeta.Basic

/-!
# Fourier integrals on frames and rectangular matrices

## Main results

* `SFMAT.hasIntegral_frame_fourier`: the characteristic function of a uniform frame is a
  normalized Bessel function.
* `SFMAT.hasIntegral_frame_etr`: the exponential moment of a uniform frame.
* `SFMAT.fourier_gram`: the Fourier transform of a function of the Gram matrix is a Hankel
  transform over the cone.

## Conventions

The Fourier phase uses angular frequency, so the Bessel argument carries the factor `1 / 4`.

## References

* Herz, *Bessel functions of matrix argument*.
-/

public noncomputable section

namespace SFMAT

open Matrix MeasureTheory

variable {l m : ℕ}

/-- The characteristic function of a uniform frame is a normalized Bessel kernel. -/
theorem hasIntegral_frame_fourier (h : m ≤ l) (A : Rect l m) :
    HasIntegral (orthogonalHaar l)
      (fun U => Complex.exp (Complex.I * (Aᵀ * frame h U).trace))
      (besselJ (l / 2 : ℂ) ((1 / 4 : ℝ) • gram A)) := by
  sorry

/-- The real exponential moment gives the frame normalizing constant. -/
theorem hasIntegral_frame_etr (h : m ≤ l) (A : Rect l m) :
    HasIntegral (orthogonalHaar l) (fun U => etr (Aᵀ * frame h U))
      (besselJ (l / 2 : ℂ) (-((1 / 4 : ℝ) • gram A))) := by
  sorry

/-- The radial Fourier integral and the cone integral converge with a common value. -/
theorem fourier_gram (h : m ≤ l) (f : Mat m → ℂ)
    (hf : Integrable (fun A => f (gram A)) (rectVolume l m)) (B : Rect l m) :
    ∃ z, HasIntegral (rectVolume l m)
      (fun A => f (gram A) * Complex.exp (-Complex.I * (Aᵀ * B).trace)) z ∧
      HasIntegralOn (cone m) (fun X => (Real.pi : ℂ) ^ ((l : ℂ) * m / 2) * f X *
        besselJ (l / 2 : ℂ) (sqrtConj X ((1 / 4 : ℝ) • gram B)) * riesz (l / 2 : ℂ) X) z := by
  sorry

end SFMAT
