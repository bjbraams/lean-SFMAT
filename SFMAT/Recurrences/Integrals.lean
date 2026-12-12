module

public import SFMAT.Basic.Series
public import SFMAT.Basic.Kernels

/-!
# Parameter shifts by integration

Laplace and beta recurrences for hypergeometric functions (DLMF §35.7).
-/

public noncomputable section

namespace SFMAT

variable {m : ℕ} [NeZero m] {A B : List ℂ} {S Y : Mat m} {a b : ℂ}

/-- Laplace integration adds an upper parameter when the transformed series
is entire or the second argument is strictly below the Laplace argument. -/
theorem laplace_pfq (ha : Good m a) (hb : Regular m (1 / 2) B) (hs : S.PosDef)
    (hy : Y.PosSemidef) (hp : A.length < B.length ∨
      A.length = B.length ∧ (S - Y).PosDef) :
    EvalOn (cone m) (fun X => etr (-(S * X)) * riesz a X * pfq A B (sand X Y))
      (detPow S (-a) * pfq (a :: A) B (sand S⁻¹ Y)) := by
  sorry

/-- A beta average inserts both parameters in the entire case. -/
theorem beta_pfq (ha : Good m a) (hb : Good m b) (hB : Regular m (1 / 2) B)
    (hy : Y.IsHermitian) (hp : A.length ≤ B.length) :
    EvalOn (interval (1 : Mat m)) (fun U => betaKernel a b U * pfq A B (sand U Y))
      (pfq (a :: A) ((a + b) :: B) Y) := by
  sorry

/-- The two-argument Laplace recurrence when the resulting series is entire. -/
theorem laplace_pfq₂ (ha : Good m a) (hb : Regular m (1 / 2) B) (hs : S.PosDef)
    (hy : Y.PosSemidef) (hp : A.length < B.length) :
    EvalOn (cone m) (fun X => etr (-(S * X)) * riesz a X * pfq₂ A B X Y)
      (detPow S (-a) * pfq₂ (a :: A) B S⁻¹ Y) := by
  sorry

end SFMAT
