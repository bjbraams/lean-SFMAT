module

public import SFMAT.Laplace.Basic
public import SFMAT.GammaBeta.Basic
public import Mathlib.Analysis.Analytic.Basic

/-!
# Holomorphy, inversion and convolution of the Laplace transform

## Main results

* `SFMAT.analyticAt_laplace`: convergence at every positive definite real matrix makes the
  transform holomorphic on the tube `S + i T`.
* `SFMAT.laplace_inversion`: the inverse Fourier integral over an integrable slice recovers the
  function at its continuity points in the cone.
* `SFMAT.ae_integrableOn_coneConvolution`, `SFMAT.LaplaceIntegrable.coneConvolution` and
  `SFMAT.laplaceSlice_coneConvolution`: the convolution theorem.
* `SFMAT.coneConvolution_riesz_add`: the Riemann–Liouville semigroup law.

## Conventions

The trace pairing counts each off-diagonal entry twice. With `n = (m + 1).choose 2` coordinates,
the inversion constant is `2 ^ (m.choose 2) / (2π) ^ n`.

## References

* DLMF §35.2.
-/

public noncomputable section

namespace SFMAT

open MeasureTheory

variable {m : ℕ} {f g : Mat m → ℂ} {S T : Mat m}

/-- Convergence at every positive definite real matrix makes the Laplace transform holomorphic
on the tube over the cone. -/
theorem analyticAt_laplace (hf : ∀ S : Mat m, S.PosDef → LaplaceIntegrable f S) (hs : S.PosDef)
    (ht : T.IsHermitian) :
    AnalyticAt ℂ (laplace f) (fun i j => S i j + Complex.I * T i j) := by
  sorry

/-- The inverse Fourier integral over an integrable slice recovers the function at each point of
the cone where it is continuous. -/
theorem laplace_inversion (hs : S.PosDef) (hf : LaplaceIntegrable f S)
    (hg : Integrable (fun T : SymMatrix m => laplaceSlice f S T) (TauCeti.symmetricLebesgue m))
    (X : SymMatrix m) (hx : X ∈ cone m) (hc : ContinuousAt (fun Y : SymMatrix m => f Y) X) :
    HasIntegralOn Set.univ (fun T => (2 : ℂ) ^ m.choose 2 / (2 * Real.pi : ℂ) ^ (m + 1).choose 2 *
      Complex.exp ((S * (X : Mat m)).trace + Complex.I * (T * (X : Mat m)).trace) *
        laplaceSlice f S T) (f X) := by
  sorry

/-- If two functions are Laplace integrable at the same real matrix, their convolution integral
converges absolutely at almost every point of the cone. -/
theorem ae_integrableOn_coneConvolution (hf : LaplaceIntegrable f S)
    (hg : LaplaceIntegrable g S) :
    ∀ᵐ (X : SymMatrix m) ∂(TauCeti.symmetricLebesgue m).restrict (cone m),
      IntegrableOn (fun Y : SymMatrix m => f ((X : Mat m) - (Y : Mat m)) * g Y)
        (interval (X : Mat m)) (TauCeti.symmetricLebesgue m) := by
  sorry

/-- The convolution of two functions Laplace integrable at `S` is Laplace integrable at `S`. -/
theorem LaplaceIntegrable.coneConvolution (hf : LaplaceIntegrable f S)
    (hg : LaplaceIntegrable g S) : LaplaceIntegrable (coneConvolution f g) S := by
  sorry

/-- The convolution theorem: on the slice through a common point of absolute convergence the
transform of the convolution is the product of the transforms. -/
theorem laplaceSlice_coneConvolution (hf : LaplaceIntegrable f S) (hg : LaplaceIntegrable g S)
    (T : Mat m) :
    laplaceSlice (coneConvolution f g) S T = laplaceSlice f S T * laplaceSlice g S T := by
  sorry

/-- The Riemann–Liouville semigroup law for a continuous compactly supported input. -/
theorem coneConvolution_riesz_add {a b : ℂ} (ha : GammaConvergent m a) (hb : GammaConvergent m b)
    (hf : Continuous (fun X : SymMatrix m => f X))
    (hk : HasCompactSupport (fun X : SymMatrix m => f X)) {X : Mat m} (hx : X.PosDef) :
    HasIntegralOn (interval X) (fun Y => riesz a (X - Y) * coneConvolution (riesz b) f Y)
      (coneConvolution (riesz (a + b)) f X) := by
  sorry

end SFMAT
