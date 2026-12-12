module

public import Mathlib.Basic.Real.Basic

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring
import Mathlib.Topology.Algebra.Polynomial
import Mathlib.Topology.Order.IntermediateValue

/-!
# Stationary equation for the Butler–Wood approximation

A unique interior root determines each eigenvalue of the saddle point.
-/

public noncomputable section

namespace SFMAT

/-- A quadratic with one known root splits off the corresponding linear factor. -/
lemma quadratic_factor_at_root {a b c r t : ℝ} (hr : a * r ^ 2 + b * r + c = 0) :
    a * t ^ 2 + b * t + c = (t - r) * (a * (t + r) + b) := by
  have hc : c = -(a * r ^ 2 + b * r) := by
    linear_combination hr
  rw [hc]
  ring

/-- A root in `(0, 1)` whose linear cofactor vanishes at another point of `(0, 1)` gives
endpoint values of nonnegative product. -/
lemma quadratic_endpoint_product_nonneg {a b c u v : ℝ}
    (hroot : a * u ^ 2 + b * u + c = 0) (hsec : a * (v + u) + b = 0)
    (hu0 : 0 < u) (hu1 : u < 1) (hv0 : 0 < v) (hv1 : v < 1) :
    0 ≤ (a * (0 : ℝ) ^ 2 + b * 0 + c) * (a * (1 : ℝ) ^ 2 + b * 1 + c) := by
  let f : ℝ → ℝ := fun t => a * t ^ 2 + b * t + c
  have h0 : f 0 = u * a * v := by
    have h0f := quadratic_factor_at_root (t := 0) hroot
    have hlin : a * u + b = -(a * v) := by
      linarith [hsec]
    calc
      f 0 = (0 - u) * (a * (0 + u) + b) := by
        simpa [f] using h0f
      _ = (0 - u) * (a * u + b) := by
        ring
      _ = u * a * v := by
        rw [hlin]
        ring
  have h1 : f 1 = (1 - u) * a * (1 - v) := by
    have h1f := quadratic_factor_at_root (t := 1) hroot
    have hlin : a * (1 + u) + b = a * (1 - v) := by
      linarith [hsec]
    calc
      f 1 = (1 - u) * (a * (1 + u) + b) := by
        simpa [f] using h1f
      _ = (1 - u) * a * (1 - v) := by
        rw [hlin]
        ring
  have hprod : f 0 * f 1 = u * v * (1 - u) * (1 - v) * a ^ 2 := by
    rw [h0, h1]
    ring
  have hnn : 0 ≤ u * v * (1 - u) * (1 - v) * a ^ 2 :=
    mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg hu0.le hv0.le) (sub_pos.2 hu1).le)
      (sub_pos.2 hv1).le) (sq_nonneg a)
  have heq : f 0 * f 1 =
      (a * (0 : ℝ) ^ 2 + b * 0 + c) * (a * (1 : ℝ) ^ 2 + b * 1 + c) := by
    simp [f]
  rw [← heq, hprod]
  exact hnn

/-- For positive beta parameters each real spectral value gives exactly one
stationary root strictly between the endpoints. -/
theorem saddleRoot_unique {a c : ℝ} (ha : 0 < a) (hc : a < c) (x : ℝ) :
    ∃! u : ℝ, u ∈ Set.Ioo 0 1 ∧ x * u ^ 2 + (c - x) * u - a = 0 := by
  let f : ℝ → ℝ := fun t => x * t ^ 2 + (c - x) * t - a
  have hf0 : f 0 = -a := by
    unfold f
    ring
  have hf1 : f 1 = c - a := by
    unfold f
    ring
  have hf0_lt : f 0 < 0 := by
    rw [hf0]
    exact neg_lt_zero.2 ha
  have hf1_pos : 0 < f 1 := by
    rw [hf1]
    exact sub_pos.2 hc
  let p : Polynomial ℝ := Polynomial.C x * Polynomial.X ^ 2 +
    Polynomial.C (c - x) * Polynomial.X - Polynomial.C a
  have hp : ∀ t, p.eval t = f t := by
    intro t
    simp only [p, f, Polynomial.eval_sub, Polynomial.eval_add, Polynomial.eval_mul,
      Polynomial.eval_pow, Polynomial.eval_C, Polynomial.eval_X]
  obtain ⟨u, hu, hfu⟩ := intermediate_value_Ioo (zero_le_one : (0 : ℝ) ≤ 1)
    (p.continuous.congr hp).continuousOn ⟨hf0_lt, hf1_pos⟩
  refine ⟨u, ⟨hu, hfu⟩, ?_⟩
  intro v hv
  have hroot : x * u ^ 2 + (c - x) * u + (-a) = 0 := by
    simpa [f, sub_eq_add_neg] using hfu
  have hfac := quadratic_factor_at_root (t := v) hroot
  have hmul : (v - u) * (x * (v + u) + (c - x)) = 0 := by
    rw [← hfac]
    simpa [sub_eq_add_neg] using hv.2
  rcases mul_eq_zero.mp hmul with hvu | hsec
  · exact sub_eq_zero.mp hvu
  · have hnn := quadratic_endpoint_product_nonneg hroot hsec hu.1 hu.2 hv.1.1 hv.1.2
    have hneg : f 0 * f 1 < 0 := mul_neg_of_neg_of_pos hf0_lt hf1_pos
    linarith [hnn, hneg]

end SFMAT
