module

public import SFMAT.Basic.Zonal
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic

import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Order.Interval.Finset.Fin
import Mathlib.Tactic.Ring

/-!
# Spectral disintegration on the real symmetric space

The density is for unordered eigenvalues and Haar probability (Muirhead,
Aspects of Multivariate Statistical Theory, Chapter 3).
-/

public noncomputable section

namespace SFMAT

open MeasureTheory Matrix

variable {m : ℕ}

/-- Vandermonde product with descending powers in the associated alternant. -/
def vandermonde (x : Fin m → ℝ) : ℝ :=
  ∏ i, ∏ j ∈ Finset.univ.filter (i < ·), (x i - x j)

/-- Each unordered pair occurs once with the smaller index first. -/
theorem vandermonde_def (x : Fin m → ℝ) :
    vandermonde x =
      ∏ i, ∏ j ∈ Finset.univ.filter (i < ·), (x i - x j) := by
  unfold vandermonde
  rfl

/-- Coordinate-measure constant for unordered real spectra. -/
def spectralConstant (m : ℕ) : ℝ :=
  ∏ i : Fin m, Real.pi ^ ((i.val : ℝ) / 2) * Real.Gamma (3 / 2) /
    Real.Gamma (1 + ((i.val : ℝ) + 1) / 2)

/-- The product uses the real half-step gamma shifts. -/
theorem spectralConstant_def (m : ℕ) :
    spectralConstant m =
      ∏ i : Fin m, Real.pi ^ ((i.val : ℝ) / 2) * Real.Gamma (3 / 2) /
        Real.Gamma (1 + ((i.val : ℝ) + 1) / 2) := by
  unfold spectralConstant
  rfl

/-- `exp p - exp q` factors as a positive exponential times a hyperbolic sine. -/
lemma exp_sub_exp_eq_exp_mul_sinh (p q : ℝ) :
    Real.exp p - Real.exp q =
      Real.exp ((p + q) / 2) * (2 * Real.sinh ((p - q) / 2)) := by
  rw [Real.sinh_eq, mul_div_cancel₀ _ two_ne_zero, mul_sub, ← Real.exp_add, ← Real.exp_add]
  have h1 : (p + q) / 2 + (p - q) / 2 = p := by
    ring
  have h2 : (p + q) / 2 + (-((p - q) / 2)) = q := by
    ring
  rw [h1, h2]

/-- The exponential prefactor is positive, so it leaves the hyperbolic factor. -/
lemma abs_exp_sub_exp (p q : ℝ) :
    |Real.exp p - Real.exp q| =
      Real.exp ((p + q) / 2) * |2 * Real.sinh ((p - q) / 2)| := by
  rw [exp_sub_exp_eq_exp_mul_sinh, abs_mul, abs_of_pos (Real.exp_pos _)]

/-- Each index lies in exactly `m - 1` strict pairs, so those pairs sum to `(m - 1)` times the
total. -/
lemma sum_filter_lt_add (u : Fin m → ℝ) :
    ∑ i, ∑ j ∈ Finset.univ.filter (fun j => i < j), (u i + u j) =
      (↑(m - 1) : ℝ) * ∑ i, u i := by
  have hfilter (i : Fin m) :
      Finset.univ.filter (fun j => i < j) = Finset.Ioi i := by
    ext j
    simp [Finset.mem_filter, Finset.mem_Ioi]
  simp_rw [hfilter, Finset.sum_add_distrib]
  have hleft : ∑ i, ∑ _ ∈ Finset.Ioi i, u i =
      ∑ i, (↑(m - 1 - i.val) : ℝ) * u i := by
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_const, nsmul_eq_mul, Fin.card_Ioi]
  have hright : ∑ i, ∑ j ∈ Finset.Ioi i, u j = ∑ j, (j.val : ℝ) * u j := by
    rw [Finset.sum_comm' (s := (Finset.univ : Finset (Fin m))) (t := fun i => Finset.Ioi i)
      (t' := Finset.univ) (s' := fun j => Finset.Iio j)
      (fun i j => by simp [Finset.mem_Ioi, Finset.mem_Iio])]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Finset.sum_const, nsmul_eq_mul, Fin.card_Iio]
  rw [hleft, hright, ← Finset.sum_add_distrib]
  have hcoeff (i : Fin m) :
      ↑(m - 1 - i.val) * u i + (i.val : ℝ) * u i = ↑(m - 1) * u i := by
    rw [← add_mul]
    have hle : i.val ≤ m - 1 := Nat.le_sub_one_of_lt i.isLt
    rw [← Nat.cast_add, Nat.sub_add_cancel hle]
  simp_rw [hcoeff, ← Finset.mul_sum]

/-- On an empty index the sum vanishes, and otherwise `m - 1` casts without truncation. -/
lemma natCast_pred_mul_sum (u : Fin m → ℝ) :
    (↑(m - 1) : ℝ) * ∑ i, u i = ((m : ℝ) - 1) * ∑ i, u i := by
  by_cases hm : m = 0
  · subst hm
    simp
  · have hle : 1 ≤ m := Nat.one_le_iff_ne_zero.mpr hm
    rw [Nat.cast_sub hle, Nat.cast_one]

/-- Strict-pair exponentials contribute `exp (((m - 1) / 2) ∑ u)`. -/
lemma prod_exp_half_pair (u : Fin m → ℝ) :
    ∏ i, ∏ j ∈ Finset.univ.filter (fun j => i < j), Real.exp ((u i + u j) / 2) =
      Real.exp ((↑(m - 1) / 2) * ∑ i, u i) := by
  simp_rw [← Real.exp_sum]
  refine congrArg Real.exp ?_
  calc
    ∑ i, ∑ j ∈ Finset.univ.filter (fun j => i < j), (u i + u j) / 2
        = ∑ i, ∑ j ∈ Finset.univ.filter (fun j => i < j), (u i + u j) * (2⁻¹) := by
          simp_rw [div_eq_mul_inv]
      _ = (∑ i, ∑ j ∈ Finset.univ.filter (fun j => i < j), (u i + u j)) * (2⁻¹) := by
          simp_rw [← Finset.sum_mul]
      _ = (↑(m - 1) * ∑ i, u i) * (2⁻¹) := by
          rw [sum_filter_lt_add]
      _ = (↑(m - 1) / 2) * ∑ i, u i := by
          ring

variable [NeZero m] in
/-- Orthogonal disintegration on the whole symmetric space. -/
theorem integral_spectral {f : Mat m → ℂ} {z : ℂ} (hf : EvalOn Set.univ f z) :
    Eval volume (fun x : Fin m → ℝ => (spectralConstant m : ℂ) * |vandermonde x| *
      ∫ U, f ((U : Mat m) * diagonal x * (U : Mat m)ᵀ) ∂orthogonalHaar m) z := by
  sorry

/-- Logarithmic coordinates in the invariant radial density cancel the common dilation. -/
theorem logRadial_weight (u : Fin m → ℝ) :
    |vandermonde (fun i => Real.exp (u i))| *
      Real.exp ((1 - ((m : ℝ) + 1) / 2) * ∑ i, u i) =
      ∏ i, ∏ j ∈ Finset.univ.filter (i < ·), |2 * Real.sinh ((u i - u j) / 2)| := by
  rw [vandermonde_def, Finset.abs_prod]
  simp_rw [Finset.abs_prod, abs_exp_sub_exp, Finset.prod_mul_distrib]
  rw [prod_exp_half_pair, mul_right_comm, ← Real.exp_add]
  have hzero : (↑(m - 1) / 2) * ∑ i, u i +
      (1 - ((m : ℝ) + 1) / 2) * ∑ i, u i = 0 := by
    have hcast := natCast_pred_mul_sum u
    calc
      (↑(m - 1) / 2) * ∑ i, u i + (1 - ((m : ℝ) + 1) / 2) * ∑ i, u i
          = (↑(m - 1) * ∑ i, u i) / 2 + (1 - ((m : ℝ) + 1) / 2) * ∑ i, u i := by
            ring
        _ = (((m : ℝ) - 1) * ∑ i, u i) / 2 + (1 - ((m : ℝ) + 1) / 2) * ∑ i, u i := by
            rw [hcast]
        _ = 0 := by
            ring
  rw [hzero, Real.exp_zero, one_mul]

end SFMAT
