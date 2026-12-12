module

public import SFMAT.Hypergeometric.Basic

/-!
# Truncation of Kummer's series by total weight

## Main results

* `SFMAT.exists_kummer_tail_bound`: on the closed cone the truncation error of Kummer's series
  after weight `N` is real, nonnegative and bounded by the Taylor remainder of `exp (tr X)`.

## References

* DLMF §35.6.
-/

public noncomputable section

namespace SFMAT

variable {m : ℕ}

/-- At a positive semidefinite argument the truncation error of Kummer's series is real,
nonnegative and bounded by the Taylor remainder of the exponential at the trace. -/
theorem exists_kummer_tail_bound {a c : ℝ} {X : Mat m} (ha : GammaConvergent m a)
    (hb : GammaConvergent m (↑c - ↑a)) (hx : X.PosSemidef) (N : ℕ) :
    ∃ e : ℝ, kummer a c X - ∑ k ∈ Finset.range (N + 1), pfqTerm [a] [c] X k = ↑e ∧
      0 ≤ e ∧ e ≤ Real.exp X.trace * X.trace ^ (N + 1) / (N + 1).factorial := by
  sorry

end SFMAT
