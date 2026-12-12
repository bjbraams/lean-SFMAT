module

public import Mathlib.Basic.Real.Basic

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Ring
import Mathlib.Topology.Algebra.Ring.Basic
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Topology.Order.IntermediateValue

/-!
# The stationary equation of the Butler–Wood approximation

## Main results

* `SFMAT.existsUnique_saddle_root`: for `0 < a < c` and every real `x` the quadratic
  `x u² + (c - x) u - a` has exactly one root in `(0, 1)`. Applied to each eigenvalue it
  determines the saddle point of the Laplace approximation to Kummer's function.

## References

* Butler and Wood, *Laplace approximations for hypergeometric functions with matrix argument*.
-/

public noncomputable section

namespace SFMAT

/-- A quadratic with a known root `r` splits off the linear factor `t - r`. -/
private theorem quadratic_factor_at_root {a b c r t : ℝ} (hr : a * r ^ 2 + b * r + c = 0) :
    a * t ^ 2 + b * t + c = (t - r) * (a * (t + r) + b) := by
  linear_combination hr

/-- If a quadratic has a root `u ∈ (0, 1)` and its cofactor at `u` vanishes at some `v ∈ (0, 1)`,
then its values at `0` and `1` have nonnegative product. -/
private theorem quadratic_endpoint_product_nonneg {a b c u v : ℝ}
    (hroot : a * u ^ 2 + b * u + c = 0) (hsec : a * (v + u) + b = 0)
    (hu0 : 0 < u) (hu1 : u < 1) (hv0 : 0 < v) (hv1 : v < 1) :
    0 ≤ c * (a + b + c) := by
  have h0 : c = u * v * a := by linear_combination hroot - u * hsec
  have h1 : a + b + c = (1 - u) * (1 - v) * a := by linear_combination hroot + (1 - u) * hsec
  have hw : 0 ≤ u * v * ((1 - u) * (1 - v)) :=
    mul_nonneg (mul_nonneg hu0.le hv0.le) (mul_nonneg (sub_nonneg.2 hu1.le) (sub_nonneg.2 hv1.le))
  rw [h1, h0]
  nlinarith [mul_nonneg hw (sq_nonneg a)]

/-- For `0 < a < c` each real spectral value `x` gives exactly one root of the stationary equation
in the open unit interval. -/
theorem existsUnique_saddle_root {a c : ℝ} (ha : 0 < a) (hc : a < c) (x : ℝ) :
    ∃! u : ℝ, u ∈ Set.Ioo 0 1 ∧ x * u ^ 2 + (c - x) * u - a = 0 := by
  have hcont : Continuous fun t : ℝ => x * t ^ 2 + (c - x) * t - a := by fun_prop
  have h0 : (0 : ℝ) ∈ Set.Ioo (x * 0 ^ 2 + (c - x) * 0 - a) (x * 1 ^ 2 + (c - x) * 1 - a) :=
    ⟨by linarith, by linarith⟩
  obtain ⟨u, hu, hfu⟩ := intermediate_value_Ioo (zero_le_one : (0 : ℝ) ≤ 1) hcont.continuousOn h0
  have hfu' : x * u ^ 2 + (c - x) * u - a = 0 := hfu
  refine ⟨u, ⟨hu, hfu'⟩, fun v hv => ?_⟩
  have hroot : x * u ^ 2 + (c - x) * u + -a = 0 := by linarith
  have hmul : (v - u) * (x * (v + u) + (c - x)) = 0 := by
    rw [← quadratic_factor_at_root (t := v) hroot]
    linarith [hv.2]
  rcases mul_eq_zero.mp hmul with hvu | hsec
  · exact sub_eq_zero.mp hvu
  · have hnn := quadratic_endpoint_product_nonneg hroot hsec hu.1 hu.2 hv.1.1 hv.1.2
    nlinarith [mul_pos ha (sub_pos.2 hc)]

end SFMAT
