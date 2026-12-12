module

public import SFMAT.Cone.Basic
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import TauCeti.Analysis.SpecialFunctions.MultivariateGamma.Basic
import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Gamma and beta functions of the real cone

This file defines the gamma function of the real symmetric cone for scalar and vector
parameters, the beta function, the normalized Riesz and beta kernels, and the Cayley
differential operator `det (∂ / ∂X)`.

## Main definitions

* `SFMAT.coneGammaVec s = ∏ i, π ^ (i / 2) * Γ(s i - i / 2)` for `s : Fin m → ℂ`.
* `SFMAT.coneGamma m a`: the gamma function of the cone, `coneGammaVec` at a constant vector.
* `SFMAT.coneBeta m a b = Γₘ(a) Γₘ(b) / Γₘ(a + b)`.
* `SFMAT.riesz a X = (det X) ^ (a - (m + 1) / 2) / Γₘ(a)`: the density of the Riesz measure.
* `SFMAT.betaKernel a b X`: the normalized beta density on the interval `0 < X < 1`.
* `SFMAT.symmetricPartialDeriv i j` and `SFMAT.cayleyOperator`: the symmetric partial
  derivatives, with factor one half off the diagonal, and their determinant.

## Main results

* `SFMAT.coneGamma_ofReal`: for real parameters `coneGamma` is TauCeti's
  `TauCeti.multivariateGamma`.
* `SFMAT.GammaConvergent.coneGamma_ne_zero` and `SFMAT.coneGamma_add_ne_zero`: the gamma
  function has no zeros in the convergence half-plane, nor at a sum of two such parameters.
* `SFMAT.coneBeta_comm` and `SFMAT.betaKernel_one_sub`.

## Notation

`Γₘ` in docstrings is `coneGamma m`. The shifts are half-integers because the Jordan
multiplicity of the real cone is one.

## References

* DLMF §35.3.
-/

public noncomputable section

namespace SFMAT

open Finset

variable {m : ℕ}

/-- The gamma function `∏ i, π ^ (i / 2) * Γ(s i - i / 2)` of the cone at a vector of
parameters (Faraut and Korányi, Chapter VII). -/
def coneGammaVec (s : Fin m → ℂ) : ℂ :=
  ∏ i, (Real.pi : ℂ) ^ ((i.val : ℂ) / 2) * Complex.Gamma (s i - i.val / 2)

/-- The defining formula of `coneGammaVec`. -/
theorem coneGammaVec_def (s : Fin m → ℂ) :
    coneGammaVec s = ∏ i, (Real.pi : ℂ) ^ ((i.val : ℂ) / 2) * Complex.Gamma (s i - i.val / 2) :=
  (rfl)

/-- The gamma function `Γₘ(a) = ∏ i, π ^ (i / 2) * Γ(a - i / 2)` of the real cone (DLMF
§35.3). -/
def coneGamma (m : ℕ) (a : ℂ) : ℂ := coneGammaVec fun _ : Fin m => a

/-- The product formula for `coneGamma`. -/
theorem coneGamma_def (m : ℕ) (a : ℂ) :
    coneGamma m a =
      ∏ i : Fin m, (Real.pi : ℂ) ^ ((i.val : ℂ) / 2) * Complex.Gamma (a - i.val / 2) := (rfl)

/-- A constant vector of parameters gives the scalar gamma function. -/
theorem coneGammaVec_const (m : ℕ) (a : ℂ) : coneGammaVec (fun _ : Fin m => a) = coneGamma m a :=
  (rfl)

/-- In rank zero the gamma function is one. -/
@[simp] theorem coneGamma_zero (a : ℂ) : coneGamma 0 a = 1 := by
  simp [coneGamma_def]

/-- In rank one the gamma function is Euler's gamma function. -/
@[simp] theorem coneGamma_one (a : ℂ) : coneGamma 1 a = Complex.Gamma a := by
  simp [coneGamma_def]

/-- `∑ i < m, i = m (m - 1) / 2` in the reals. -/
private theorem sum_range_natCast (m : ℕ) : ∑ i ∈ range m, (i : ℝ) = m * (m - 1) / 2 := by
  induction m with
  | zero => simp
  | succ n ih =>
    rw [sum_range_succ, ih]
    push_cast
    ring

/-- For real parameters the gamma function of the cone is TauCeti's multivariate gamma
function. -/
theorem coneGamma_ofReal (m : ℕ) (a : ℝ) :
    coneGamma m a = TauCeti.multivariateGamma m a := by
  have hpi (i : Fin m) :
      (Real.pi : ℂ) ^ ((i.val : ℂ) / 2) = ((Real.pi ^ ((i.val : ℝ) / 2) : ℝ) : ℂ) := by
    rw [Complex.ofReal_cpow Real.pi_pos.le]
    push_cast
    rfl
  have hgamma (i : Fin m) :
      Complex.Gamma ((a : ℂ) - i.val / 2) = (Real.Gamma (a - i.val / 2) : ℂ) := by
    rw [← Complex.Gamma_ofReal]
    push_cast
    rfl
  have hsum : ∑ i : Fin m, (i.val : ℝ) / 2 = (m : ℝ) * ((m : ℝ) - 1) / 4 := by
    rw [← sum_div, Fin.sum_univ_eq_sum_range (fun i => (i : ℝ)), sum_range_natCast]
    ring
  rw [coneGamma_def, prod_mul_distrib, TauCeti.multivariateGamma_def]
  simp_rw [hpi, hgamma]
  rw [← Complex.ofReal_prod, ← Complex.ofReal_prod, ← Real.rpow_sum_of_pos Real.pi_pos, hsum,
    Complex.ofReal_mul]

/-- Each half-step argument in the open right half-plane makes the gamma product nonzero. -/
theorem coneGamma_ne_zero_of_re {a : ℂ} (ha : ∀ i : Fin m, 0 < (a - (i.val : ℂ) / 2).re) :
    coneGamma m a ≠ 0 := by
  rw [coneGamma_def]
  exact prod_ne_zero_iff.mpr fun i _ => mul_ne_zero
    (Complex.cpow_ne_zero_iff.mpr (Or.inl (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)))
    (Complex.Gamma_ne_zero_of_re_pos (ha i))

/-- A parameter in the convergence half-plane has nonzero gamma function. -/
theorem GammaConvergent.coneGamma_ne_zero {a : ℂ} (ha : GammaConvergent m a) :
    coneGamma m a ≠ 0 := by
  refine coneGamma_ne_zero_of_re fun i => ?_
  rw [gammaConvergent_iff] at ha
  have hi : (i.val : ℝ) + 1 ≤ m := by exact_mod_cast i.isLt
  rw [Complex.sub_re, Complex.div_ofNat_re, Complex.natCast_re]
  linarith

/-- The sum of two parameters in the convergence half-plane has nonzero gamma function, also in
rank zero, where the half-plane is not closed under addition. -/
theorem coneGamma_add_ne_zero {a b : ℂ} (ha : GammaConvergent m a) (hb : GammaConvergent m b) :
    coneGamma m (a + b) ≠ 0 := by
  refine coneGamma_ne_zero_of_re fun i => ?_
  rw [gammaConvergent_iff] at ha hb
  have hi : (i.val : ℝ) + 1 ≤ m := by exact_mod_cast i.isLt
  rw [Complex.sub_re, Complex.add_re, Complex.div_ofNat_re, Complex.natCast_re]
  linarith [(Nat.cast_nonneg i.val : (0 : ℝ) ≤ i.val)]

/-- The beta function `Γₘ(a) Γₘ(b) / Γₘ(a + b)` of the real cone (DLMF §35.3). -/
def coneBeta (m : ℕ) (a b : ℂ) : ℂ := coneGamma m a * coneGamma m b / coneGamma m (a + b)

/-- The defining formula of `coneBeta`. -/
theorem coneBeta_def (m : ℕ) (a b : ℂ) :
    coneBeta m a b = coneGamma m a * coneGamma m b / coneGamma m (a + b) := (rfl)

/-- The beta function is symmetric in its parameters. -/
theorem coneBeta_comm (m : ℕ) (a b : ℂ) : coneBeta m a b = coneBeta m b a := by
  rw [coneBeta_def, coneBeta_def, mul_comm, add_comm a b]

/-- The density `(det X) ^ (a - (m + 1) / 2) / Γₘ(a)` of the Riesz measure. It is a locally
integrable density on the cone exactly when `GammaConvergent m a`. -/
def riesz (a : ℂ) (X : Mat m) : ℂ := detPow X (a - dimDivRank m) / coneGamma m a

/-- The defining formula of `riesz`. -/
theorem riesz_def (a : ℂ) (X : Mat m) :
    riesz a X = detPow X (a - dimDivRank m) / coneGamma m a := (rfl)

/-- The beta density `(det X) ^ (a - p) (det (1 - X)) ^ (b - p) / Bₘ(a, b)`, with
`p = (m + 1) / 2`, on the matrix interval `0 < X < 1`. It is integrable there exactly when
both parameters are in the convergence half-plane. -/
def betaKernel (a b : ℂ) (X : Mat m) : ℂ :=
  detPow X (a - dimDivRank m) * detPow (1 - X) (b - dimDivRank m) / coneBeta m a b

/-- The defining formula of `betaKernel`. -/
theorem betaKernel_def (a b : ℂ) (X : Mat m) :
    betaKernel a b X =
      detPow X (a - dimDivRank m) * detPow (1 - X) (b - dimDivRank m) / coneBeta m a b := (rfl)

/-- Reflecting `X` to `1 - X` interchanges the two beta parameters. -/
theorem betaKernel_one_sub (a b : ℂ) (X : Mat m) :
    betaKernel a b (1 - X) = betaKernel b a X := by
  rw [betaKernel_def, betaKernel_def, sub_sub_cancel, mul_comm, coneBeta_comm]

/-- The derivative of `f` at `X` in the symmetric direction `(Eᵢⱼ + Eⱼᵢ) / 2`. This is the
coordinate derivative `∂ / ∂xᵢⱼ` on the diagonal and half of it off the diagonal, the convention
of the trace pairing (DLMF §35.3). -/
def symmetricPartialDeriv (i j : Fin m) (f : Mat m → ℂ) (X : Mat m) : ℂ :=
  deriv (fun t : ℝ => f (X + (t / 2) • (Matrix.single i j 1 + Matrix.single j i 1))) 0

/-- The defining formula of `symmetricPartialDeriv`. -/
theorem symmetricPartialDeriv_def (i j : Fin m) (f : Mat m → ℂ) (X : Mat m) :
    symmetricPartialDeriv i j f X =
      deriv (fun t : ℝ => f (X + (t / 2) • (Matrix.single i j 1 + Matrix.single j i 1))) 0 :=
  (rfl)

/-- The Cayley operator `det (∂ / ∂X)` of symmetric partial derivatives, expanded over
permutations. -/
def cayleyOperator (f : Mat m → ℂ) (X : Mat m) : ℂ :=
  ∑ σ : Equiv.Perm (Fin m), ((Equiv.Perm.sign σ : ℤ) : ℂ) *
    (List.finRange m).foldr (fun i g => symmetricPartialDeriv i (σ i) g) f X

/-- The defining formula of `cayleyOperator`. -/
theorem cayleyOperator_def (f : Mat m → ℂ) (X : Mat m) :
    cayleyOperator f X =
      ∑ σ : Equiv.Perm (Fin m), ((Equiv.Perm.sign σ : ℤ) : ℂ) *
        (List.finRange m).foldr (fun i g => symmetricPartialDeriv i (σ i) g) f X := (rfl)

end SFMAT
