module

public import SFMAT.Basic.Powers
public import SFMAT.Basic.Kernels

/-!
# Vector gamma integrals and simplex integrals

The real cone uses the coordinate measure of DLMF §35.3.
-/

public noncomputable section

namespace SFMAT

open MeasureTheory

variable {m : ℕ} [NeZero m] {a b : ℂ}

/-- The successive half-step inequalities are necessary and sufficient for
absolute convergence of the vector gamma integral. -/
theorem gammaVec_integrable_iff (s : Fin m → ℂ) :
    IntegrableOn (fun X : SymMatrix m =>
      etr (-(X : Mat m)) * vectorPower s X * detPow (X : Mat m) (-halfDim m))
      (cone m) (TauCeti.symmetricLebesgue m) ↔
      ∀ i, (i.val : ℝ) / 2 < (s i).re := by
  sorry

/-- Scaling the matrix beta interval introduces the determinant of its upper endpoint. -/
theorem beta_scaled (ha : Good m a) (hb : Good m b) {X : Mat m} (hx : X.PosDef) :
    EvalOn (interval X) (fun Y => detPow Y (a - halfDim m) * detPow (X - Y) (b - halfDim m))
      (beta m a b * detPow X (a + b - halfDim m)) := by
  sorry

/-- In the density range the additive convolution of two Riesz densities
is the density for the sum of their parameters. -/
theorem riesz_convolution (ha : Good m a) (hb : Good m b) {X : Mat m} (hx : X.PosDef) :
    EvalOn (interval X) (fun Y => riesz a (X - Y) * riesz b Y) (riesz (a + b) X) := by
  sorry

/-- The last simplex coordinate is the positive residual of the first k matrices.
For k zero the product measure is a point mass. -/
theorem dirichlet_integral {k : ℕ} (a : Fin k → ℂ) (ha : ∀ i, Good m (a i))
    (hb : Good m b) :
    Eval ((Measure.pi fun _ : Fin k => TauCeti.symmetricLebesgue m).restrict
      {U | (∀ i, U i ∈ cone m) ∧ (1 - ∑ i, (U i : Mat m)).PosDef})
      (fun U => (∏ i, detPow (U i : Mat m) (a i - halfDim m)) *
        detPow (1 - ∑ i, (U i : Mat m)) (b - halfDim m))
      ((∏ i, gamma m (a i)) * gamma m b / gamma m ((∑ i, a i) + b)) := by
  sorry

end SFMAT
