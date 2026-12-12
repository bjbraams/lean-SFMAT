module

public import SFMAT.Confluent.Basic
public import SFMAT.Hypergeometric.Basic
public import Mathlib.Analysis.Asymptotics.AsymptoticEquivalent

/-!
# Asymptotics along rays

## Main results

* `SFMAT.isEquivalent_kummer_neg` and `SFMAT.isEquivalent_kummer_pos`: the leading behaviour of
  `₁F₁(a; c; ∓tX)` as `t → ∞`, from the two endpoints of the beta integral.
* `SFMAT.isBigO_psi_remainder`: the asymptotic expansion of Tricomi's function in inverse powers
  of `t`.

## References

* DLMF §35.6.
-/

public noncomputable section

namespace SFMAT

open Filter Topology Asymptotics

variable {m : ℕ} {X : Mat m} {a c : ℝ}

/-- Along the negative ray Kummer's function decays like a determinant power, from the lower
endpoint of the beta integral. -/
theorem isEquivalent_kummer_neg (ha : GammaConvergent m a) (hb : GammaConvergent m (↑c - ↑a))
    (hx : X.PosDef) :
    (fun t : ℝ => kummer a c (-(t • X))) ~[atTop]
      (fun t : ℝ => coneGamma m c / coneGamma m (↑c - ↑a) * detPow (t • X) (-↑a)) := by
  sorry

/-- Along the positive ray Kummer's function grows like an exponential times a determinant power,
from the upper endpoint of the beta integral. -/
theorem isEquivalent_kummer_pos (ha : GammaConvergent m a) (hb : GammaConvergent m (↑c - ↑a))
    (hx : X.PosDef) :
    (fun t : ℝ => kummer a c (t • X)) ~[atTop]
      (fun t : ℝ => coneGamma m c / coneGamma m a * etr (t • X) * detPow (t • X) (↑a - ↑c)) := by
  sorry

/-- After the leading determinant power is removed, Tricomi's function has an asymptotic
expansion in inverse powers of `t`: truncation after weight `N` leaves an error of order
`t ^ (-(N + 1))`. -/
theorem isBigO_psi_remainder (ha : GammaConvergent m a) (c : ℝ) (hx : X.PosDef) (N : ℕ) :
    (fun t : ℝ => detPow (t • X) a * psi a c (t • X) -
      ∑ k ∈ Finset.range (N + 1),
        pfqTerm [↑a, ↑a + dimDivRank m - ↑c] [] X⁻¹ k * (-(t : ℂ)⁻¹) ^ k)
      =O[atTop] (fun t : ℝ => (t⁻¹) ^ (N + 1)) := by
  sorry

end SFMAT
