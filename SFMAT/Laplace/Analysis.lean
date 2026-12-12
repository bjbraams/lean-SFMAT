module

public import SFMAT.Basic.SecondKind

/-!
# Laplace slices, inversion and convolution

The Fourier normalization accounts for both copies of each off-diagonal entry
in the trace pairing (DLMF §35.2).
-/

public noncomputable section

namespace SFMAT

open MeasureTheory

variable {m : ℕ}

/-- Absolute convergence at a real damping matrix. -/
def Damp (f : Mat m → ℂ) (S : Mat m) : Prop :=
  IntegrableOn (fun X : SymMatrix m => etr (-(S * (X : Mat m))) * f X)
    (cone m) (TauCeti.symmetricLebesgue m)

/-- Only the values on the positive cone enter the absolute convergence test. -/
theorem Damp_iff (f : Mat m → ℂ) (S : Mat m) :
    Damp f S ↔
      IntegrableOn (fun X : SymMatrix m => etr (-(S * (X : Mat m))) * f X)
        (cone m) (TauCeti.symmetricLebesgue m) := Iff.rfl

/-- Laplace transform in complex matrix coordinates. -/
def laplace (f : Mat m → ℂ) (Z : Fin m → Fin m → ℂ) : ℂ :=
  coneIntegral fun X => Complex.exp (-(Matrix.of Z * X.map Complex.ofReal).trace) * f X

/-- The complex phase uses the bilinear trace pairing. -/
theorem laplace_def (f : Mat m → ℂ) (Z : Fin m → Fin m → ℂ) :
    laplace f Z =
      coneIntegral fun X => Complex.exp (-(Matrix.of Z * X.map Complex.ofReal).trace) * f X := by
  unfold laplace
  rfl

/-- Fourier slice of the Laplace transform at a real damping matrix. -/
def slice (f : Mat m → ℂ) (S T : Mat m) : ℂ :=
  laplace f (fun i j => S i j + Complex.I * T i j)

/-- The imaginary coordinate is the Fourier variable. -/
theorem slice_def (f : Mat m → ℂ) (S T : Mat m) :
    slice f S T =
      laplace f (fun i j => S i j + Complex.I * T i j) := by
  unfold slice
  rfl

/-- Additive convolution of two functions extended by zero off the cone. -/
def convolution (f g : Mat m → ℂ) (X : Mat m) : ℂ :=
  ∫ Y in interval X, f (X - (Y : Mat m)) * g Y ∂TauCeti.symmetricLebesgue m

/-- At a positive argument the integration domain is the open matrix interval. -/
theorem convolution_def (f g : Mat m → ℂ) (X : Mat m) :
    convolution f g X =
      ∫ Y in interval X, f (X - (Y : Mat m)) * g Y ∂TauCeti.symmetricLebesgue m := by
  unfold convolution
  rfl

variable [NeZero m] {f g : Mat m → ℂ} {S T : Mat m}

/-- Convergence at every positive damping matrix gives holomorphy on the tube. -/
theorem analyticAt_laplace (hf : ∀ S : Mat m, S.PosDef → Damp f S) (hs : S.PosDef)
    (ht : T.IsHermitian) :
    AnalyticAt ℂ (laplace f) (fun i j => S i j + Complex.I * T i j) := by
  sorry

/-- The inverse Fourier integral on an integrable slice recovers the original
function at interior continuity points. -/
theorem laplace_inversion (hs : S.PosDef) (hf : Damp f S)
    (hg : Integrable (fun T : SymMatrix m => slice f S T) (TauCeti.symmetricLebesgue m))
    (X : SymMatrix m) (hx : X ∈ cone m) (hc : ContinuousAt (fun Y : SymMatrix m => f Y) X) :
    let n := m * (m + 1) / 2
    EvalOn Set.univ (fun T => (2 : ℂ) ^ (n - m) / (2 * Real.pi : ℂ) ^ n *
      Complex.exp ((S * (X : Mat m)).trace + Complex.I * (T * (X : Mat m)).trace) *
        slice f S T) (f X) := by
  sorry

/-- Absolute damping gives almost everywhere existence of the convolution
and multiplicativity on the whole vertical slice. -/
theorem laplace_convolution (hs : S.PosDef) (hf : Damp f S) (hg : Damp g S) :
    (∀ᵐ (X : SymMatrix m) ∂(TauCeti.symmetricLebesgue m).restrict (cone m),
      IntegrableOn (fun Y : SymMatrix m => f ((X : Mat m) - (Y : Mat m)) * g Y)
        (interval (X : Mat m)) (TauCeti.symmetricLebesgue m)) ∧
    Damp (convolution f g) S ∧ ∀ T : Mat m, T.IsHermitian →
      slice (convolution f g) S T = slice f S T * slice g S T := by
  sorry

/-- The Riemann–Liouville semigroup law for a continuous compactly supported input. -/
theorem fractional_add {a b : ℂ} (ha : Good m a) (hb : Good m b)
    (hf : Continuous (fun X : SymMatrix m => f X))
    (hk : HasCompactSupport (fun X : SymMatrix m => f X)) {X : Mat m} (hx : X.PosDef) :
    EvalOn (interval X) (fun Y => riesz a (X - Y) * convolution (riesz b) f Y)
      (convolution (riesz (a + b)) f X) := by
  sorry

end SFMAT
