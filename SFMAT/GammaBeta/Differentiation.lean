module

public import SFMAT.GammaBeta.Basic

/-!
# The Cayley identity on the cone

## Main results

* `SFMAT.cayleyOperator_detPow`: `det (∂ / ∂X) (det X) ^ s = ∏ i, (s + i / 2) (det X) ^ (s - 1)`
  on the cone, the Cayley identity for symmetric matrices.

## References

* DLMF §35.3.
-/

public noncomputable section

namespace SFMAT

variable {m : ℕ}

/-- The Cayley identity: the operator `det (∂ / ∂X)` multiplies the determinant power
`(det X) ^ s` by the Bernstein–Sato factor `∏ i, (s + i / 2)` and lowers its exponent by one. -/
theorem cayleyOperator_detPow (s : ℂ) {X : Mat m} (hx : X.PosDef) :
    cayleyOperator (fun Y => detPow Y s) X =
      (∏ i : Fin m, (s + i.val / 2)) * detPow X (s - 1) := by
  sorry

end SFMAT
