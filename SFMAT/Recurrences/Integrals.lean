module

public import SFMAT.Hypergeometric.Basic
public import SFMAT.GammaBeta.Basic

/-!
# Parameter shifts by integration

## Main results

* `SFMAT.laplace_pfq`: Laplace integration against a Riesz density adds an upper parameter.
* `SFMAT.beta_pfq`: integration against a beta density adds an upper and a lower parameter.
* `SFMAT.laplace_pfq₂`: the Laplace recurrence for two matrix arguments.

## References

* DLMF §35.8.
-/

public noncomputable section

namespace SFMAT

variable {m : ℕ} {A B : List ℂ} {S Y : Mat m} {a b : ℂ}

/-- Laplace integration adds an upper parameter when the transformed series
is entire or the second argument is strictly below the Laplace argument. -/
theorem laplace_pfq (ha : GammaConvergent m a) (hb : LowerAdmissible m (1 / 2) B) (hs : S.PosDef)
    (hy : Y.PosSemidef) (hp : A.length < B.length ∨
      A.length = B.length ∧ (S - Y).PosDef) :
    HasIntegralOn (cone m) (fun X => etr (-(S * X)) * riesz a X * pfq A B (sqrtConj X Y))
      (detPow S (-a) * pfq (a :: A) B (sqrtConj S⁻¹ Y)) := by
  sorry

/-- A beta average inserts both parameters in the entire case. -/
theorem beta_pfq (ha : GammaConvergent m a) (hb : GammaConvergent m b)
    (hB : LowerAdmissible m (1 / 2) B) (hy : Y.IsHermitian) (hp : A.length ≤ B.length) :
    HasIntegralOn (interval (1 : Mat m)) (fun U => betaKernel a b U * pfq A B (sqrtConj U Y))
      (pfq (a :: A) ((a + b) :: B) Y) := by
  sorry

/-- The two-argument Laplace recurrence when the resulting series is entire. -/
theorem laplace_pfq₂ (ha : GammaConvergent m a) (hb : LowerAdmissible m (1 / 2) B) (hs : S.PosDef)
    (hy : Y.PosSemidef) (hp : A.length < B.length) :
    HasIntegralOn (cone m) (fun X => etr (-(S * X)) * riesz a X * pfq₂ A B X Y)
      (detPow S (-a) * pfq₂ (a :: A) B S⁻¹ Y) := by
  sorry

end SFMAT
