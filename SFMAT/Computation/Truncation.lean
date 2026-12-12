module

public import SFMAT.Basic.Series

/-!
# Kummer truncation by total weight

The exponential Taylor remainder bounds the error on the nonnegative cone
via the beta integral of DLMF §35.6.
-/

public noncomputable section

namespace SFMAT

variable {m : ℕ} [NeZero m]

/-- For nonnegative arguments the error is real, nonnegative and bounded
by the exponential remainder estimate at the trace. -/
theorem kummer_tail {a c : ℝ} {X : Mat m} (ha : Good m a) (hb : Good m (↑c - ↑a))
    (hx : X.PosSemidef) (N : ℕ) :
    ∃ e : ℝ, kummer a c X - ∑ k ∈ Finset.range (N + 1), term [a] [c] X k = ↑e ∧
      0 ≤ e ∧ e ≤ Real.exp X.trace * X.trace ^ (N + 1) / (N + 1).factorial := by
  sorry

end SFMAT
