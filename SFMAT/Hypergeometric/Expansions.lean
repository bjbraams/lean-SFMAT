module

public import SFMAT.Hypergeometric.Basic

/-!
# The binomial series

## Main results

* `SFMAT.hasSum_pfqTerm_binomial`: `₁F₀(a; X) = det (1 - X) ^ (-a)` for `-1 < X < 1`.
* `SFMAT.hasSum_pfqTerm_binomial_smul_one`: at the scalar matrix `t • 1` the binomial series
  is `(1 - t) ^ (-m a)`.

## References

* DLMF §35.8.
-/

public noncomputable section

namespace SFMAT

open Matrix

variable {m : ℕ} {X : Mat m}

/-- The binomial series of a symmetric contraction sums to a determinant power. -/
theorem hasSum_pfqTerm_binomial (a : ℂ) (hl : (1 + X).PosDef) (hu : (1 - X).PosDef) :
    HasSum (pfqTerm [a] [] X) (detPow (1 - X) (-a)) := by
  sorry

/-- At a scalar matrix the binomial series has exponent `-m a`. -/
theorem hasSum_pfqTerm_binomial_smul_one (a : ℂ) {t : ℝ} (ht : |t| < 1) :
    HasSum (pfqTerm [a] [] (t • (1 : Mat m))) ((1 - (t : ℂ)) ^ (-(m : ℂ) * a)) := by
  obtain ⟨hl, hu⟩ := abs_lt.mp ht
  have hpos {c : ℝ} (hc : 0 < c) : (c • (1 : Mat m)).PosDef := PosDef.one.smul hc
  have hadd : (1 + t • (1 : Mat m)) = (1 + t) • 1 := by rw [add_smul, one_smul]
  have hsub : (1 - t • (1 : Mat m)) = (1 - t) • 1 := by rw [sub_smul, one_smul]
  have h := hasSum_pfqTerm_binomial a (hadd ▸ hpos (by linarith)) (hsub ▸ hpos (by linarith))
  have harg : (m : ℝ) * ((1 - t : ℝ) : ℂ).arg = 0 := by
    rw [Complex.arg_ofReal_of_nonneg (by linarith), mul_zero]
  have hcpow := Complex.cpow_nat_mul' (x := ((1 - t : ℝ) : ℂ)) (n := m)
    (by rw [harg]; linarith [Real.pi_pos]) (by rw [harg]; exact Real.pi_pos.le) (-a)
  rw [hsub, detPow_def, det_smul, det_one, mul_one, Fintype.card_fin, Complex.ofReal_pow,
    ← hcpow, Complex.ofReal_sub, Complex.ofReal_one, mul_neg, ← neg_mul] at h
  exact h

end SFMAT
