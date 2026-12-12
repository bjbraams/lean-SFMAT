module

public import SFMAT.Basic.Series
public import SFMAT.Basic.Gamma

/-!
# Parameter limits and the Kummer–Gauss Laplace pair

Limits are taken on the positive real parameter ray (DLMF §§35.6–35.7).
-/

public noncomputable section

namespace SFMAT

open Filter Topology

variable {m : ℕ} [NeZero m] {A B : List ℂ} {X : Mat m}

/-- Scaling down the argument removes an upper parameter tending to infinity. -/
theorem pfq_upper_limit (hb : Regular m (1 / 2) B) (hp : A.length ≤ B.length)
    (hx : X.IsHermitian) :
    Tendsto (fun t : ℝ => pfq (↑t :: A) B (t⁻¹ • X)) atTop (𝓝 (pfq A B X)) := by
  sorry

/-- Scaling up the argument removes a large lower parameter in the open convergence region. -/
theorem pfq_lower_limit (hb : Regular m (1 / 2) B) (hx : X.IsHermitian)
    (hp : A.length ≤ B.length ∨
      A.length = B.length + 1 ∧ (1 + X).PosDef ∧ (1 - X).PosDef) :
    Tendsto (fun t : ℝ => pfq A (↑t :: B) (t • X)) atTop (𝓝 (pfq A B X)) := by
  sorry

/-- Laplace integration turns Kummer's function into the Gauss function. -/
theorem laplace_kummer {b c : ℂ} (a : ℂ) (hc : Regular m (1 / 2) [c]) (hb : Good m b)
    {S Y : Mat m} (hs : S.PosDef) (hy : Y.PosSemidef) (hlt : (S - Y).PosDef) :
    EvalOn (cone m) (fun T => etr (-(S * T)) * detPow T (b - halfDim m) *
      kummer a c (sand T Y))
      (gamma m b * detPow S (-b) * pfq [a, b] [c] (sand S⁻¹ Y)) := by
  sorry

end SFMAT
