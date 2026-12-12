module

public import TauCeti.MeasureTheory.Measure.SymmetricMatrix.Lebesgue
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Integral.IntegrableOn
public import Mathlib.Analysis.Matrix.Order
import TauCeti.MeasureTheory.Measure.SymmetricMatrix.PosDef

/-!
# The real symmetric cone

This file fixes the setting of the library: real symmetric `m × m` matrices with the coordinate
Lebesgue measure of TauCeti, the open cone of positive definite matrices, and the scalar
functions on the cone that occur in every integral formula.

## Main definitions

* `SFMAT.Mat m` and `SFMAT.SymMatrix m`: real `m × m` matrices and the real subspace of symmetric
  ones, which carries the measure `TauCeti.symmetricLebesgue m` of the independent entries on and
  above the diagonal.
* `SFMAT.cone m`: the open cone of positive definite matrices.
* `SFMAT.interval T`: the matrix interval of all `X` with `0 < X < T` in the Löwner order.
* `SFMAT.sqrtConj X Y = X ^ (1 / 2) * Y * X ^ (1 / 2)`: the symmetric representative of the
  product argument `XY`.
* `SFMAT.etr X = exp (tr X)` and `SFMAT.detPow X a = (det X) ^ a` with the principal power.
* `SFMAT.dimDivRank m = (m + 1) / 2`, the dimension of the cone divided by its rank.
* `SFMAT.GammaConvergent m a`: the half-plane `(m - 1) / 2 < re a` in which the cone gamma
  integral converges absolutely.
* `SFMAT.HasIntegral μ f z` and `SFMAT.HasIntegralOn s f z`: `f` is absolutely integrable and its
  integral equals `z`; the second form integrates over a set `s` of symmetric matrices.
* `SFMAT.coneIntegral f`: the integral of `f` over the cone.

## Main results

* `SFMAT.measurableSet_cone` and `SFMAT.measurableSet_interval`.
* `SFMAT.detPow_inv`: `(det X⁻¹) ^ a = (det X) ^ (-a)` for positive determinant.
* The algebra of `etr`, `detPow` and `sqrtConj`: `SFMAT.etr_add`, `SFMAT.detPow_add`,
  `SFMAT.det_sqrtConj`, `SFMAT.detPow_sqrtConj`, `SFMAT.trace_sqrtConj`.
* Uniqueness, congruence and scaling rules for `SFMAT.HasIntegral` and `SFMAT.HasIntegralOn`.

## Conventions

An evaluation `HasIntegral μ f z` always includes absolute integrability, so a formula with
value `0` is not a statement about a non-integrable function.

## References

* DLMF §35.1. The conventions for the symmetric subspace, the cone and the coordinate measure are
  adapted from Bastiaan J Braams, `lean-DLMF/DLMF/MatrixArgument/Basic.lean` (see `CREDITS.md`).
-/

public noncomputable section

namespace SFMAT

open MeasureTheory
open scoped MatrixOrder

/-- Real square matrices of size `m`. -/
abbrev Mat (m : ℕ) := Matrix (Fin m) (Fin m) ℝ

/-- The real symmetric matrices of size `m`, carrying TauCeti's coordinate measure. -/
abbrev SymMatrix (m : ℕ) := selfAdjoint.submodule ℝ (Mat m)

variable {m : ℕ}

/-- The underlying matrix of an element of the symmetric subspace is symmetric. -/
theorem isHermitian_coe (X : SymMatrix m) : (X : Mat m).IsHermitian :=
  Matrix.isHermitian_iff_isSelfAdjoint.mpr X.2

/-! ### The cone and matrix intervals -/

/-- The open cone of positive definite matrices in the symmetric subspace. -/
def cone (m : ℕ) : Set (SymMatrix m) := {X | (X : Mat m).PosDef}

/-- A symmetric matrix lies in the cone exactly when it is positive definite. -/
@[simp] theorem mem_cone (X : SymMatrix m) : X ∈ cone m ↔ (X : Mat m).PosDef := Iff.rfl

/-- The cone is a measurable set. -/
theorem measurableSet_cone : MeasurableSet (cone m) :=
  TauCeti.measurableSet_posDefMatrix m

/-- The matrix interval of all symmetric `X` with `0 < X < T` in the Löwner order. It is empty
when `T` is not symmetric. -/
def interval (T : Mat m) : Set (SymMatrix m) :=
  {X | X ∈ cone m ∧ (T - (X : Mat m)).PosDef}

/-- Membership in the matrix interval: both `X` and `T - X` are positive definite. -/
theorem mem_interval (T : Mat m) (X : SymMatrix m) :
    X ∈ interval T ↔ (X : Mat m).PosDef ∧ (T - (X : Mat m)).PosDef := Iff.rfl

/-- Matrix intervals are measurable sets. -/
theorem measurableSet_interval (T : Mat m) : MeasurableSet (interval T) := by
  by_cases hT : T.IsHermitian
  · let T' : SymMatrix m := ⟨T, Matrix.isHermitian_iff_isSelfAdjoint.mp hT⟩
    have h : interval T = cone m ∩ (fun X => T' - X) ⁻¹' cone m := by
      ext X
      exact Iff.rfl
    rw [h]
    exact measurableSet_cone.inter
      (measurableSet_cone.preimage (continuous_const.sub continuous_id).measurable)
  · have h : interval T = ∅ := by
      refine Set.eq_empty_of_forall_notMem fun X hX => hT ?_
      simpa using hX.2.isHermitian.add (isHermitian_coe X)
    rw [h]
    exact MeasurableSet.empty

/-! ### Scalar functions on the cone -/

/-- The symmetric representative `X ^ (1 / 2) * Y * X ^ (1 / 2)` of the product argument `XY`,
used for positive semidefinite `X` (DLMF §35.1). -/
def sqrtConj (X Y : Mat m) : Mat m := CFC.sqrt X * Y * CFC.sqrt X

/-- The defining formula of `sqrtConj`. -/
theorem sqrtConj_def (X Y : Mat m) : sqrtConj X Y = CFC.sqrt X * Y * CFC.sqrt X := (rfl)

/-- `sqrtConj X` is linear in its second argument; here, it commutes with negation. -/
theorem sqrtConj_neg (X Y : Mat m) : sqrtConj X (-Y) = -sqrtConj X Y := by
  rw [sqrtConj_def, sqrtConj_def, mul_neg, neg_mul]

/-- For positive semidefinite `T` the representatives along `U` and `1 - U` add up to `T`. -/
theorem sqrtConj_add_sqrtConj_one_sub {T : Mat m} (hT : T.PosSemidef) (U : Mat m) :
    sqrtConj T U + sqrtConj T (1 - U) = T := by
  rw [sqrtConj_def, sqrtConj_def, ← add_mul, ← mul_add, add_sub_cancel, mul_one,
    CFC.sqrt_mul_sqrt_self T hT.nonneg]

/-- For positive semidefinite `T` the representative has the trace of the product `TY`. -/
theorem trace_sqrtConj {T : Mat m} (hT : T.PosSemidef) (Y : Mat m) :
    (sqrtConj T Y).trace = (T * Y).trace := by
  rw [sqrtConj_def, Matrix.trace_mul_cycle, CFC.sqrt_mul_sqrt_self T hT.nonneg]

/-- For symmetric `Y` the representative is symmetric, since `CFC.sqrt T` is self-adjoint for
every `T`. -/
theorem isHermitian_sqrtConj (T : Mat m) {Y : Mat m} (hY : Y.IsHermitian) :
    (sqrtConj T Y).IsHermitian := by
  have hs : Matrix.conjTranspose (CFC.sqrt T) = CFC.sqrt T := (CFC.sqrt_nonneg T).isSelfAdjoint
  have h := Matrix.isHermitian_conjTranspose_mul_mul (CFC.sqrt T) hY
  rwa [hs] at h

/-- For positive semidefinite `T` the representative has determinant `det T * det U`. -/
theorem det_sqrtConj {T : Mat m} (hT : T.PosSemidef) (U : Mat m) :
    (sqrtConj T U).det = T.det * U.det := by
  rw [sqrtConj_def, Matrix.det_mul, Matrix.det_mul, hT.det_sqrt, RCLike.sqrt_real, mul_right_comm,
    ← sq, Real.sq_sqrt hT.det_nonneg]

/-- The exponential of the trace, as a complex number. -/
def etr (X : Mat m) : ℂ := Real.exp X.trace

/-- The defining formula of `etr`. -/
theorem etr_def (X : Mat m) : etr X = Real.exp X.trace := (rfl)

/-- The exponential trace of the zero matrix is one. -/
@[simp] theorem etr_zero : etr (0 : Mat m) = 1 := by
  simp [etr_def]

/-- The exponential trace turns sums into products. -/
theorem etr_add (X Y : Mat m) : etr (X + Y) = etr X * etr Y := by
  rw [etr_def, etr_def, etr_def, Matrix.trace_add, Real.exp_add, Complex.ofReal_mul]

/-- The principal complex power `(det X) ^ a` of the determinant, used on the cone. -/
def detPow (X : Mat m) (a : ℂ) : ℂ := (X.det : ℂ) ^ a

/-- The defining formula of `detPow`. -/
theorem detPow_def (X : Mat m) (a : ℂ) : detPow X a = (X.det : ℂ) ^ a := (rfl)

/-- Every power of the determinant of the identity is one. -/
@[simp] theorem detPow_one (a : ℂ) : detPow (1 : Mat m) a = 1 := by
  rw [detPow_def, Matrix.det_one, Complex.ofReal_one, Complex.one_cpow]

/-- Determinant powers add in the exponent when the determinant is nonzero. -/
theorem detPow_add {X : Mat m} (hX : X.det ≠ 0) (a b : ℂ) :
    detPow X (a + b) = detPow X a * detPow X b :=
  Complex.cpow_add _ _ (Complex.ofReal_ne_zero.mpr hX)

/-- For a matrix with positive determinant, a power of the inverse is the opposite power. -/
theorem detPow_inv {X : Mat m} (hX : 0 < X.det) (a : ℂ) : detPow X⁻¹ a = detPow X (-a) := by
  rw [detPow_def, detPow_def, Matrix.det_nonsing_inv, Ring.inverse_eq_inv', Complex.ofReal_inv,
    Complex.inv_cpow _ _ (by rw [Complex.arg_ofReal_of_nonneg hX.le]; exact Real.pi_ne_zero.symm),
    Complex.cpow_neg]

/-- For positive semidefinite factors a determinant power of the symmetric representative
splits into the powers of the two factors. -/
theorem detPow_sqrtConj {T U : Mat m} (hT : T.PosSemidef) (hU : U.PosSemidef) (a : ℂ) :
    detPow (sqrtConj T U) a = detPow T a * detPow U a := by
  rw [detPow_def, det_sqrtConj hT U, Complex.ofReal_mul,
    Complex.mul_cpow_ofReal_nonneg hT.det_nonneg hU.det_nonneg, detPow_def, detPow_def]

/-- The dimension `m (m + 1) / 2` of the real cone divided by its rank `m`. -/
def dimDivRank (m : ℕ) : ℂ := (m + 1 : ℂ) / 2

/-- The defining formula of `dimDivRank`. -/
theorem dimDivRank_def (m : ℕ) : dimDivRank m = (m + 1 : ℂ) / 2 := (rfl)

/-- The half-plane `(m - 1) / 2 < re a` in which the gamma integral of the cone converges
absolutely (DLMF §35.3). -/
def GammaConvergent (m : ℕ) (a : ℂ) : Prop := ((m : ℝ) - 1) / 2 < a.re

/-- The defining inequality of `GammaConvergent`. -/
theorem gammaConvergent_iff (m : ℕ) (a : ℂ) :
    GammaConvergent m a ↔ ((m : ℝ) - 1) / 2 < a.re := Iff.rfl

/-- For positive rank the convergence half-plane is closed under addition. It is not for
`m = 0`, where the half-plane is `-1 / 2 < re a`. -/
theorem GammaConvergent.add [NeZero m] {a b : ℂ} (ha : GammaConvergent m a)
    (hb : GammaConvergent m b) : GammaConvergent m (a + b) := by
  rw [gammaConvergent_iff] at ha hb ⊢
  have hm : (1 : ℝ) ≤ m := Nat.one_le_cast.mpr NeZero.one_le
  rw [Complex.add_re]
  linarith [div_nonneg (sub_nonneg.mpr hm) (zero_le_two : (0 : ℝ) ≤ 2)]

/-! ### Integral evaluations -/

section HasIntegral

variable {α E : Type*} [MeasurableSpace α] [NormedAddCommGroup E] [NormedSpace ℝ E]
  {μ : Measure α} {f g : α → E} {z w : E}

/-- `f` is absolutely integrable for `μ` and its integral equals `z`. -/
def HasIntegral (μ : Measure α) (f : α → E) (z : E) : Prop :=
  Integrable f μ ∧ ∫ x, f x ∂μ = z

/-- The defining conditions of `HasIntegral`. -/
theorem hasIntegral_iff : HasIntegral μ f z ↔ Integrable f μ ∧ ∫ x, f x ∂μ = z := Iff.rfl

/-- An integrable function has its integral as value. -/
theorem hasIntegral_integral (hf : Integrable f μ) : HasIntegral μ f (∫ x, f x ∂μ) :=
  ⟨hf, rfl⟩

/-- An evaluation includes integrability, also when its value is zero. -/
theorem HasIntegral.integrable (h : HasIntegral μ f z) : Integrable f μ := h.1

/-- An evaluation determines the integral. -/
theorem HasIntegral.integral_eq (h : HasIntegral μ f z) : ∫ x, f x ∂μ = z := h.2

/-- Two evaluations of the same integral agree. -/
theorem HasIntegral.unique (hz : HasIntegral μ f z) (hw : HasIntegral μ f w) : z = w :=
  hz.2.symm.trans hw.2

/-- An evaluation transfers to an almost everywhere equal function. -/
theorem HasIntegral.congr_ae (h : HasIntegral μ f z) (hfg : f =ᵐ[μ] g) : HasIntegral μ g z :=
  ⟨h.1.congr hfg, by rw [← integral_congr_ae hfg, h.2]⟩

/-- Scaling the integrand by a constant scales the value. -/
theorem HasIntegral.const_mul {𝕜 : Type*} [RCLike 𝕜] {f : α → 𝕜} {z : 𝕜}
    (h : HasIntegral μ f z) (c : 𝕜) : HasIntegral μ (fun x => c * f x) (c * z) :=
  ⟨h.1.const_mul c, by rw [integral_const_mul, h.2]⟩

end HasIntegral

section HasIntegralOn

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {s : Set (SymMatrix m)}
  {f g : Mat m → E} {z : E}

/-- `f` is absolutely integrable on the set `s` of symmetric matrices, for the coordinate
measure, and its integral over `s` equals `z`. -/
def HasIntegralOn (s : Set (SymMatrix m)) (f : Mat m → E) (z : E) : Prop :=
  HasIntegral ((TauCeti.symmetricLebesgue m).restrict s) (fun X => f X) z

/-- The defining condition of `HasIntegralOn`. -/
theorem hasIntegralOn_iff : HasIntegralOn s f z ↔
    HasIntegral ((TauCeti.symmetricLebesgue m).restrict s) (fun X => f X) z := Iff.rfl

/-- An evaluation over a set has at most one value. -/
theorem HasIntegralOn.unique {w : E} (hz : HasIntegralOn s f z) (hw : HasIntegralOn s f w) :
    z = w :=
  HasIntegral.unique hz hw

/-- Only the values on symmetric matrices enter an evaluation. -/
theorem HasIntegralOn.congr_symm (h : HasIntegralOn s f z) (hfg : ∀ X : SymMatrix m, f X = g X) :
    HasIntegralOn s g z := by
  rw [hasIntegralOn_iff, ← funext hfg]
  exact h

/-- Only the values on the domain of integration enter an evaluation. -/
theorem HasIntegralOn.congr_on (h : HasIntegralOn s f z) (hs : MeasurableSet s)
    (hfg : ∀ X ∈ s, f X = g X) : HasIntegralOn s g z :=
  HasIntegral.congr_ae h (ae_restrict_of_forall_mem hs hfg)

/-- Scaling the integrand by a constant scales the value. -/
theorem HasIntegralOn.const_mul {f : Mat m → ℂ} {z : ℂ} (h : HasIntegralOn s f z) (c : ℂ) :
    HasIntegralOn s (fun X => c * f X) (c * z) :=
  HasIntegral.const_mul h c

/-- The integral of `f` over the positive definite cone for the coordinate measure. -/
def coneIntegral (f : Mat m → E) : E :=
  ∫ X in cone m, f X ∂TauCeti.symmetricLebesgue m

/-- The defining formula of `coneIntegral`. -/
theorem coneIntegral_def (f : Mat m → E) :
    coneIntegral f = ∫ X in cone m, f X ∂TauCeti.symmetricLebesgue m := (rfl)

/-- An integrable function on the cone has its cone integral as value. -/
theorem hasIntegralOn_coneIntegral {f : Mat m → E}
    (hf : MeasureTheory.IntegrableOn (fun X : SymMatrix m => f X) (cone m)
      (TauCeti.symmetricLebesgue m)) :
    HasIntegralOn (cone m) f (coneIntegral f) := by
  rw [hasIntegralOn_iff, coneIntegral_def]
  exact hasIntegral_integral hf

/-- An evaluation over the cone determines the cone integral. -/
theorem HasIntegralOn.coneIntegral_eq (h : HasIntegralOn (cone m) f z) : coneIntegral f = z :=
  h.integral_eq

end HasIntegralOn

end SFMAT
