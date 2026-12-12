module

public import SFMAT.GammaBeta.Basic
public import SFMAT.Basic.Powers
public import Mathlib.MeasureTheory.Constructions.Pi

/-!
# Vector gamma integrals and Dirichlet integrals

## Main results

* `SFMAT.coneGammaVec_integrable_iff`: the gamma integral of the generalized power
  `vectorPower s` for the invariant measure converges absolutely exactly when `i / 2 < re sᵢ` for
  every row `i`.
* `SFMAT.dirichlet_integral`: the matrix Dirichlet integral over the simplex of `k` positive
  matrices with positive residual.

## References

* Faraut and Korányi, *Analysis on Symmetric Cones*, Chapter VII.
* DLMF §35.3.
-/

public noncomputable section

namespace SFMAT

open MeasureTheory

variable {m : ℕ} {b : ℂ}

/-- The gamma integral of a generalized power for the invariant measure `(det X) ^ (-p) dX`
converges absolutely exactly when every exponent satisfies `i / 2 < re sᵢ`. -/
theorem coneGammaVec_integrable_iff (s : Fin m → ℂ) :
    IntegrableOn (fun X : SymMatrix m =>
      etr (-(X : Mat m)) * vectorPower s X * detPow (X : Mat m) (-dimDivRank m))
      (cone m) (TauCeti.symmetricLebesgue m) ↔
      ∀ i, (i.val : ℝ) / 2 < (s i).re := by
  sorry

/-- The matrix Dirichlet integral over the matrices `U₀, …, Uₖ₋₁` in the cone with
`1 - ∑ Uᵢ` positive definite. For `k = 0` the product measure is a point mass and both sides
equal one. -/
theorem dirichlet_integral {k : ℕ} (a : Fin k → ℂ) (ha : ∀ i, GammaConvergent m (a i))
    (hb : GammaConvergent m b) :
    HasIntegral ((Measure.pi fun _ : Fin k => TauCeti.symmetricLebesgue m).restrict
      {U | (∀ i, U i ∈ cone m) ∧ (1 - ∑ i, (U i : Mat m)).PosDef})
      (fun U => (∏ i, detPow (U i : Mat m) (a i - dimDivRank m)) *
        detPow (1 - ∑ i, (U i : Mat m)) (b - dimDivRank m))
      ((∏ i, coneGamma m (a i)) * coneGamma m b / coneGamma m ((∑ i, a i) + b)) := by
  sorry

end SFMAT
