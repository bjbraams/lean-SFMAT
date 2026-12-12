module

public import SFMAT.Cone.Basic
public import Mathlib.MeasureTheory.Integral.IntegrableOn

/-!
# The Laplace transform on the cone

## Main definitions

* `SFMAT.LaplaceIntegrable f S`: `X ↦ etr (-SX) f(X)` is integrable on the cone.
* `SFMAT.laplace f Z = ∫_{X > 0} exp (-tr (Z X)) f(X) dX` for a complex matrix `Z`, given by its
  entries so that `laplace f` lives on a normed space.
* `SFMAT.laplaceSlice f S T`: the transform at `Z = S + i T`, the Fourier transform of the damped
  function at frequency `T`.
* `SFMAT.coneConvolution f g X = ∫_{0 < Y < X} f(X - Y) g(Y) dY`: additive convolution of
  functions extended by zero off the cone.

## Conventions

The trace pairing counts each off-diagonal entry twice, which fixes the Fourier normalization
in the inversion formula.

## References

* DLMF §35.2.
-/

public noncomputable section

namespace SFMAT

open MeasureTheory

variable {m : ℕ}

/-- The Laplace integral of `f` converges absolutely at the real matrix `S`. -/
def LaplaceIntegrable (f : Mat m → ℂ) (S : Mat m) : Prop :=
  IntegrableOn (fun X : SymMatrix m => etr (-(S * (X : Mat m))) * f X)
    (cone m) (TauCeti.symmetricLebesgue m)

/-- The defining condition of `LaplaceIntegrable`. -/
theorem laplaceIntegrable_iff (f : Mat m → ℂ) (S : Mat m) :
    LaplaceIntegrable f S ↔
      IntegrableOn (fun X : SymMatrix m => etr (-(S * (X : Mat m))) * f X)
        (cone m) (TauCeti.symmetricLebesgue m) := Iff.rfl

/-- The Laplace transform of `f` at the complex matrix with entries `Z`, using the bilinear
trace pairing (DLMF §35.2). -/
def laplace (f : Mat m → ℂ) (Z : Fin m → Fin m → ℂ) : ℂ :=
  coneIntegral fun X => Complex.exp (-(Matrix.of Z * X.map Complex.ofReal).trace) * f X

/-- The defining formula of `laplace`. -/
theorem laplace_def (f : Mat m → ℂ) (Z : Fin m → Fin m → ℂ) :
    laplace f Z =
      coneIntegral fun X => Complex.exp (-(Matrix.of Z * X.map Complex.ofReal).trace) * f X :=
  (rfl)

/-- The Laplace transform on the vertical slice through the real matrix `S`, as a function of the
Fourier variable `T`. -/
def laplaceSlice (f : Mat m → ℂ) (S T : Mat m) : ℂ :=
  laplace f (fun i j => S i j + Complex.I * T i j)

/-- The defining formula of `laplaceSlice`. -/
theorem laplaceSlice_def (f : Mat m → ℂ) (S T : Mat m) :
    laplaceSlice f S T = laplace f (fun i j => S i j + Complex.I * T i j) := (rfl)

/-- The additive convolution `∫_{0 < Y < X} f(X - Y) g(Y) dY` on the cone. -/
def coneConvolution (f g : Mat m → ℂ) (X : Mat m) : ℂ :=
  ∫ Y in interval X, f (X - (Y : Mat m)) * g Y ∂TauCeti.symmetricLebesgue m

/-- The defining formula of `coneConvolution`. -/
theorem coneConvolution_def (f g : Mat m → ℂ) (X : Mat m) :
    coneConvolution f g X =
      ∫ Y in interval X, f (X - (Y : Mat m)) * g Y ∂TauCeti.symmetricLebesgue m := (rfl)

end SFMAT
