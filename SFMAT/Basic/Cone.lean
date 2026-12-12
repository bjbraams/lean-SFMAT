module

public import TauCeti.MeasureTheory.Measure.SymmetricMatrix.Lebesgue
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Analysis.Matrix.Order

/-!
# Real symmetric matrices and cone integrals

The cone and interval use independent upper-triangle coordinates as in
DLMF.MatrixArgument.Basic (§35.1). Integral evaluations include absolute integrability.
-/

public noncomputable section

namespace SFMAT

open MeasureTheory
open scoped MatrixOrder

/-- Real square matrices of size m. -/
abbrev Mat (m : ℕ) := Matrix (Fin m) (Fin m) ℝ

/-- The real symmetric subspace carrying TauCeti's coordinate measure (DLMF §35.1). -/
abbrev SymMatrix (m : ℕ) := selfAdjoint.submodule ℝ (Mat m)

variable {m : ℕ}

/-- The open positive cone in the symmetric subspace. -/
def cone (m : ℕ) : Set (SymMatrix m) := {X | (X : Mat m).PosDef}

/-- Cone membership tests positive definiteness of the underlying matrix. -/
@[simp] theorem mem_cone (X : SymMatrix m) : X ∈ cone m ↔ (X : Mat m).PosDef := Iff.rfl

/-- The open interval between zero and a matrix in the Löwner order. -/
def interval (T : Mat m) : Set (SymMatrix m) :=
  {X | X ∈ cone m ∧ (T - (X : Mat m)).PosDef}

/-- Both differences from the endpoints must be positive definite. -/
theorem mem_interval (T : Mat m) (X : SymMatrix m) :
    X ∈ interval T ↔ (X : Mat m).PosDef ∧ (T - (X : Mat m)).PosDef := Iff.rfl

/-- A symmetric representative of the product argument for positive semidefinite X
and symmetric Y (DLMF §35.1). -/
def sand (X Y : Mat m) : Mat m := CFC.sqrt X * Y * CFC.sqrt X

/-- The square root acts on both sides of the second factor. -/
theorem sand_def (X Y : Mat m) :
    sand X Y =
      CFC.sqrt X * Y * CFC.sqrt X := by
  unfold sand
  rfl

/-- Exponential of the real trace, viewed as a complex scalar. -/
def etr (X : Mat m) : ℂ := Real.exp X.trace

/-- The trace is taken before exponentiation. -/
theorem etr_def (X : Mat m) :
    etr X =
      Real.exp X.trace := by
  unfold etr
  rfl

/-- The determinant raised to a complex power, used on the positive cone. -/
def detPow (X : Mat m) (a : ℂ) : ℂ := (X.det : ℂ) ^ a

/-- The determinant power uses the principal complex power. -/
theorem detPow_def (X : Mat m) (a : ℂ) :
    detPow X a =
      (X.det : ℂ) ^ a := by
  unfold detPow
  rfl

/-- Dimension divided by rank for the real cone of positive rank. -/
def halfDim (m : ℕ) : ℂ := (m + 1 : ℂ) / 2

/-- For real symmetric matrices the dimension factor is a half-integer. -/
theorem halfDim_def (m : ℕ) :
    halfDim m =
      (m + 1 : ℂ) / 2 := by
  unfold halfDim
  rfl

/-- Half-plane of absolute convergence for the cone gamma integral. -/
def Good (m : ℕ) (a : ℂ) : Prop := ((m : ℝ) - 1) / 2 < a.re

/-- The convergence threshold is half the rank minus one half. -/
theorem Good_iff (m : ℕ) (a : ℂ) :
    Good m a ↔
      ((m : ℝ) - 1) / 2 < a.re := Iff.rfl

/-- The integrand is integrable and has the given integral. -/
def Eval {E : Type*} [MeasurableSpace E] (μ : Measure E) (f : E → ℂ) (z : ℂ) : Prop :=
  Integrable f μ ∧ (∫ x, f x ∂μ) = z

/-- Evaluation gives both absolute integrability and the value. -/
theorem Eval_iff {E : Type*} [MeasurableSpace E] (μ : Measure E) (f : E → ℂ) (z : ℂ) :
    Eval μ f z ↔
      Integrable f μ ∧ (∫ x, f x ∂μ) = z := Iff.rfl

/-- An absolutely integrable function admits evaluation at its integral. -/
theorem eval_integral {E : Type*} [MeasurableSpace E] {μ : Measure E} {f : E → ℂ}
    (hf : Integrable f μ) : Eval μ f (∫ x, f x ∂μ) := ⟨hf, rfl⟩

/-- An integral evaluation entails integrability, including when its value is zero. -/
theorem Eval.integrable {E : Type*} [MeasurableSpace E] {μ : Measure E} {f : E → ℂ}
    {z : ℂ} (h : Eval μ f z) : Integrable f μ := h.1

/-- Recover the value from an integral evaluation. -/
theorem Eval.integral_eq {E : Type*} [MeasurableSpace E] {μ : Measure E} {f : E → ℂ}
    {z : ℂ} (h : Eval μ f z) : (∫ x, f x ∂μ) = z := h.2

/-- Two evaluations of the same integral agree. -/
theorem Eval.unique {E : Type*} [MeasurableSpace E] {μ : Measure E} {f : E → ℂ}
    {z w : ℂ} (hz : Eval μ f z) (hw : Eval μ f w) : z = w :=
  hz.2.symm.trans hw.2

/-- Integrate a matrix function on a symmetric domain with coordinate measure. -/
def EvalOn (s : Set (SymMatrix m)) (f : Mat m → ℂ) (z : ℂ) : Prop :=
  Eval ((TauCeti.symmetricLebesgue m).restrict s) (fun X => f X) z

/-- The domain restriction acts on the coordinate measure. -/
theorem EvalOn_iff (s : Set (SymMatrix m)) (f : Mat m → ℂ) (z : ℂ) :
    EvalOn s f z ↔
      Eval ((TauCeti.symmetricLebesgue m).restrict s) (fun X => f X) z := Iff.rfl

end SFMAT
