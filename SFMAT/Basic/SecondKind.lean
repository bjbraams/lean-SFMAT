module

public import SFMAT.Basic.Kernels

/-!
# Second-kind functions on the real cone

Tricomi and K-Bessel integrals use coordinate measure (DLMF §§35.5–35.6
and Herz, Bessel functions of matrix argument).
-/

public noncomputable section

namespace SFMAT

open MeasureTheory

variable {m : ℕ}

/-- Integral over positive definite matrices in independent coordinates. -/
def coneIntegral (f : Mat m → ℂ) : ℂ :=
  ∫ X in cone m, f X ∂TauCeti.symmetricLebesgue m

/-- Restrict the coordinate measure to the positive cone. -/
theorem coneIntegral_def (f : Mat m → ℂ) :
    coneIntegral f =
      ∫ X in cone m, f X ∂TauCeti.symmetricLebesgue m := by
  unfold coneIntegral
  rfl

/-- An absolutely convergent evaluation determines the cone integral. -/
theorem EvalOn.coneIntegral_eq {f : Mat m → ℂ} {z : ℂ} (h : EvalOn (cone m) f z) :
    coneIntegral f = z := by
  rw [coneIntegral_def]
  exact ((EvalOn_iff ..).mp h).integral_eq

/-- Confluent hypergeometric function of the second kind in its integral range. -/
def psi (a c : ℂ) (X : Mat m) : ℂ :=
  coneIntegral fun T => etr (-(X * T)) * riesz a T * detPow (1 + T) (c - a - halfDim m)

/-- The Tricomi integral uses the normalized Riesz density. -/
theorem psi_def (a c : ℂ) (X : Mat m) :
    psi a c X =
      coneIntegral fun T => etr (-(X * T)) * riesz a T * detPow (1 + T) (c - a - halfDim m) := by
  unfold psi
  rfl

/-- The K-Bessel function for a positive argument and complex order. -/
def besselK (ν : ℂ) (X : Mat m) : ℂ :=
  coneIntegral fun T => etr (-T - X * T⁻¹) * detPow T (ν - halfDim m)

/-- The inverse term damps the integrand at the boundary. -/
theorem besselK_def (ν : ℂ) (X : Mat m) :
    besselK ν X =
      coneIntegral fun T => etr (-T - X * T⁻¹) * detPow T (ν - halfDim m) := by
  unfold besselK
  rfl

end SFMAT
