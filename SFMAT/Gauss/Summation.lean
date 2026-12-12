module

public import SFMAT.Hypergeometric.Basic
public import SFMAT.GammaBeta.Basic

/-!
# Euler's integral and Gauss summation at the identity

## Main results

* `SFMAT.gauss_euler`: Euler's beta integral for `₂F₁(a, b; c; X)` on the interval `-1 < X < 1`,
  where the series converges.
* `SFMAT.hasSum_pfqTerm_gauss_one`: Gauss's summation formula at `X = 1`.
* `SFMAT.pfq_gauss_neg_nat_one`: the terminating Chu–Vandermonde case.

## References

* DLMF §35.7.
-/

public noncomputable section

namespace SFMAT

variable {m : ℕ} {a b c : ℂ}

/-- Euler's beta integral for symmetric arguments with spectrum in `(-1, 1)`. -/
theorem gauss_euler (a : ℂ) (hb : GammaConvergent m b) (hcb : GammaConvergent m (c - b))
    {X : Mat m} (hu : (1 - X).PosDef) (hl : (1 + X).PosDef) :
    HasIntegralOn (interval (1 : Mat m))
      (fun U => betaKernel b (c - b) U * detPow (1 - sqrtConj U X) (-a))
      (pfq [a, b] [c] X) := by
  sorry

/-- Gauss's summation formula at the identity, with excess `c - a - b` in the convergence
half-plane. -/
theorem hasSum_pfqTerm_gauss_one (hb : GammaConvergent m b) (hcb : GammaConvergent m (c - b))
    (he : GammaConvergent m (c - a - b)) :
    HasSum (pfqTerm [a, b] [c] (1 : Mat m))
      (coneGamma m c * coneGamma m (c - a - b) /
        (coneGamma m (c - a) * coneGamma m (c - b))) := by
  sorry

/-- The terminating Chu–Vandermonde summation at the identity. Only admissibility of the lower
parameter is needed. -/
theorem pfq_gauss_neg_nat_one (N : ℕ) (b : ℂ) (hc : LowerAdmissible m (1 / 2) [c]) :
    pfq [-(N : ℂ), b] [c] (1 : Mat m) =
      partitionPochhammer (1 / 2) (c - b) (fun _ : Fin m => N) /
        partitionPochhammer (1 / 2) c (fun _ : Fin m => N) := by
  sorry

end SFMAT
