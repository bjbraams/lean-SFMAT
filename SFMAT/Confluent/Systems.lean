module

public import SFMAT.Confluent.Basic
public import SFMAT.Hypergeometric.Basic
public import SFMAT.Basic.Radial

/-!
# The confluent differential system and Tricomi's function

## Main results

* `SFMAT.kummer_system`: on a simple spectrum Kummer's function solves the confluent system of
  partial differential equations in the eigenvalues.
* `SFMAT.integrableOn_psi` and `SFMAT.hasIntegralOn_psi`: Tricomi's integral converges absolutely
  at positive definite arguments.
* `SFMAT.hasIntegralOn_psi_zero` and `SFMAT.psi_zero`: the value at the zero matrix is a quotient
  of gamma functions.
* `SFMAT.psi_transform`: Tricomi's transformation
  `Ψ(a, c; X) = (det X) ^ (p - c) Ψ(a + p - c, 2p - c; X)` with `p = (m + 1) / 2`.

## References

* DLMF §35.6.
-/

public noncomputable section

namespace SFMAT

open MeasureTheory

variable {m : ℕ} {a c : ℂ} {X : Mat m}

/-- Kummer's confluent system of partial differential equations at a simple real spectrum. -/
theorem kummer_system (a : ℂ) (hc : LowerAdmissible m (1 / 2) [c]) (x : Fin m → ℝ)
    (hd : Function.Injective x) (i : Fin m) :
    (x i : ℂ) * radialDeriv (radialDeriv (fun y => kummer a c (Matrix.diagonal y)) i) i x +
      (c - (dimDivRank m - 1) - x i) * radialDeriv (fun y => kummer a c (Matrix.diagonal y)) i x +
      interaction id (fun y => kummer a c (Matrix.diagonal y)) i x =
        a * kummer a c (Matrix.diagonal x) := by
  sorry

/-- Tricomi's integral converges absolutely at every positive definite argument. -/
theorem integrableOn_psi (ha : GammaConvergent m a) (c : ℂ) (hx : X.PosDef) :
    IntegrableOn (fun T : SymMatrix m =>
      etr (-(X * (T : Mat m))) * riesz a (T : Mat m) *
        detPow (1 + (T : Mat m)) (c - a - dimDivRank m))
      (cone m) (TauCeti.symmetricLebesgue m) := by
  sorry

/-- At every positive definite argument Tricomi's function is the value of an absolutely
convergent integral. -/
theorem hasIntegralOn_psi (ha : GammaConvergent m a) (c : ℂ) (hx : X.PosDef) :
    HasIntegralOn (cone m)
      (fun T => etr (-(X * T)) * riesz a T * detPow (1 + T) (c - a - dimDivRank m))
      (psi a c X) := by
  rw [psi_def]
  exact hasIntegralOn_coneIntegral (integrableOn_psi ha c hx)

/-- At the zero matrix Tricomi's integral converges under the extra decay condition and equals a
quotient of gamma functions. -/
theorem hasIntegralOn_psi_zero (ha : GammaConvergent m a)
    (hc : GammaConvergent m (dimDivRank m - c)) :
    HasIntegralOn (cone m) (fun T => riesz a T * detPow (1 + T) (c - a - dimDivRank m))
      (coneGamma m (dimDivRank m - c) / coneGamma m (a + dimDivRank m - c)) := by
  sorry

/-- The value of Tricomi's function at the zero matrix. -/
theorem psi_zero (ha : GammaConvergent m a) (hc : GammaConvergent m (dimDivRank m - c)) :
    psi a c (0 : Mat m) = coneGamma m (dimDivRank m - c) / coneGamma m (a + dimDivRank m - c) := by
  rw [psi_def]
  refine HasIntegralOn.coneIntegral_eq ((hasIntegralOn_psi_zero ha hc).congr_symm fun T => ?_)
  rw [zero_mul, neg_zero, etr_zero, one_mul]

/-- Tricomi's transformation, where both defining integrals converge. -/
theorem psi_transform (ha : GammaConvergent m a) (hb : GammaConvergent m (a + dimDivRank m - c))
    (hx : X.PosDef) :
    psi a c X =
      detPow X (dimDivRank m - c) * psi (a + dimDivRank m - c) (2 * dimDivRank m - c) X := by
  sorry

end SFMAT
