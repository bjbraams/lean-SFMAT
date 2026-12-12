module

public import SFMAT.Integration.Basic
public import SFMAT.Basic.Orthogonal
public import SFMAT.Basic.Vandermonde
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp

/-!
# Spectral disintegration on the real symmetric matrices

## Main results

* `SFMAT.hasIntegral_spectral`: the integral of an absolutely integrable function over the real
  symmetric matrices is the integral over unordered real spectra `x` of
  `c |Δ(x)| ∫ f(U diag(x) Uᵀ) dU`, with `c = SFMAT.spectralConstant m` and Haar probability `dU`.
* `SFMAT.abs_vandermonde_exp_mul_exp`: in logarithmic spectral coordinates the Vandermonde
  factor of the invariant measure is `∏_{i < j} |2 sinh ((uᵢ - uⱼ) / 2)|`.

## References

* Muirhead, *Aspects of Multivariate Statistical Theory*, Chapter 3.
-/

public noncomputable section

namespace SFMAT

open MeasureTheory Matrix Finset

variable {m : ℕ}

/-- Spectral disintegration of an absolutely integrable function on the symmetric matrices. -/
theorem hasIntegral_spectral {f : Mat m → ℂ} {z : ℂ} (hf : HasIntegralOn Set.univ f z) :
    HasIntegral volume (fun x : Fin m → ℝ => (spectralConstant m : ℂ) * |vandermonde x| *
      ∫ U, f ((U : Mat m) * diagonal x * (U : Mat m)ᵀ) ∂orthogonalHaar m) z := by
  sorry

/-- Each index lies in exactly `m - 1` pairs `i < j`. -/
private theorem sum_Ioi_add (u : Fin m → ℝ) :
    ∑ i, ∑ j ∈ Ioi i, (u i + u j) = ((m : ℝ) - 1) * ∑ i, u i := by
  simp_rw [sum_add_distrib]
  have hleft : ∑ i, ∑ _j ∈ Ioi i, u i = ∑ i, ((m - 1 - i.val : ℕ) : ℝ) * u i := by
    simp_rw [sum_const, nsmul_eq_mul, Fin.card_Ioi]
  have hright : ∑ i, ∑ j ∈ Ioi i, u j = ∑ j, (j.val : ℝ) * u j := by
    rw [sum_comm' (t' := univ) (s' := fun j => Iio j) (fun i j => by simp)]
    simp_rw [sum_const, nsmul_eq_mul, Fin.card_Iio]
  rw [hleft, hright, ← sum_add_distrib, mul_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [← add_mul, ← Nat.cast_add, Nat.sub_add_cancel (Nat.le_sub_one_of_lt i.isLt),
    Nat.cast_sub (Nat.one_le_of_lt i.isLt), Nat.cast_one]

/-- In logarithmic spectral coordinates the Vandermonde factor of the invariant measure
`(det X) ^ (-(m + 1) / 2) dX` is a product of hyperbolic sines. -/
theorem abs_vandermonde_exp_mul_exp (u : Fin m → ℝ) :
    |vandermonde (fun i => Real.exp (u i))| * Real.exp ((1 - ((m : ℝ) + 1) / 2) * ∑ i, u i) =
      ∏ i, ∏ j ∈ Ioi i, |2 * Real.sinh ((u i - u j) / 2)| := by
  have hexp (p q : ℝ) :
      |Real.exp p - Real.exp q| = Real.exp ((p + q) / 2) * |2 * Real.sinh ((p - q) / 2)| := by
    have h : Real.exp p - Real.exp q =
        Real.exp ((p + q) / 2) * (2 * Real.sinh ((p - q) / 2)) := by
      rw [Real.sinh_eq, mul_div_cancel₀ _ two_ne_zero, mul_sub, ← Real.exp_add, ← Real.exp_add]
      congr 2 <;> ring
    rw [h, abs_mul, abs_of_pos (Real.exp_pos _)]
  rw [vandermonde_def]
  simp_rw [abs_prod, hexp, prod_mul_distrib, ← Real.exp_sum]
  rw [mul_right_comm, ← Real.exp_add]
  have hzero : ∑ i, ∑ j ∈ Ioi i, (u i + u j) / 2 + (1 - ((m : ℝ) + 1) / 2) * ∑ i, u i = 0 := by
    simp_rw [← sum_div]
    rw [sum_Ioi_add]
    ring
  rw [hzero, Real.exp_zero, one_mul]

end SFMAT
