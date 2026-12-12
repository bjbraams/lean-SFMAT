module

public import SFMAT.Basic.Series
public import SFMAT.Basic.SecondKind

/-!
# Asymptotics along positive rays

Kummer endpoint limits and the Tricomi inverse-power expansion (DLMF §35.6).
-/

public noncomputable section

namespace SFMAT

open Filter Topology Asymptotics

variable {m : ℕ} [NeZero m] {X : Mat m} {a c : ℝ}

/-- The negative ray samples the lower endpoint of the beta integral. -/
theorem kummer_large_neg (ha : Good m a) (hb : Good m (↑c - ↑a)) (hx : X.PosDef) :
    (fun t : ℝ => kummer a c (-(t • X))) ~[atTop]
      (fun t : ℝ => gamma m c / gamma m (↑c - ↑a) * detPow (t • X) (-↑a)) := by
  sorry

/-- The positive ray samples the upper endpoint of the beta integral. -/
theorem kummer_large_pos (ha : Good m a) (hb : Good m (↑c - ↑a)) (hx : X.PosDef) :
    (fun t : ℝ => kummer a c (t • X)) ~[atTop]
      (fun t : ℝ => gamma m c / gamma m a * etr (t • X) * detPow (t • X) (↑a - ↑c)) := by
  sorry

/-- After removing the leading determinant power, truncation through weight N
leaves an error of order at most the next inverse power. -/
theorem psi_remainder (ha : Good m a) (c : ℝ) (hx : X.PosDef) (N : ℕ) :
    (fun t : ℝ => detPow (t • X) a * psi a c (t • X) -
      ∑ k ∈ Finset.range (N + 1),
        term [↑a, ↑a + halfDim m - ↑c] [] X⁻¹ k * (-(t : ℂ)⁻¹) ^ k)
      =O[atTop] (fun t : ℝ => (t⁻¹) ^ (N + 1)) := by
  sorry

end SFMAT
