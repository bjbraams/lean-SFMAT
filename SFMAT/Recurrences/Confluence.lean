module

public import SFMAT.Recurrences.Integrals

/-!
# Parameter limits and the Laplace transform of Kummer's function

## Main results

* `SFMAT.tendsto_pfq_cons_upper` and `SFMAT.tendsto_pfq_cons_lower`: confluence, a parameter
  tending to infinity along the positive reals is removed after rescaling the argument.
* `SFMAT.laplace_kummer`: Laplace integration turns `₁F₁(a; c)` into `₂F₁(a, b; c)`, a case of
  `SFMAT.laplace_pfq`.

## References

* DLMF §§35.6–35.8.
-/

public noncomputable section

namespace SFMAT

open Filter Topology

variable {m : ℕ} {A B : List ℂ} {X : Mat m}

/-- Scaling down the argument removes an upper parameter tending to infinity. -/
theorem tendsto_pfq_cons_upper (hb : LowerAdmissible m (1 / 2) B) (hp : A.length ≤ B.length)
    (hx : X.IsHermitian) :
    Tendsto (fun t : ℝ => pfq (↑t :: A) B (t⁻¹ • X)) atTop (𝓝 (pfq A B X)) := by
  sorry

/-- Scaling up the argument removes a large lower parameter in the open convergence region. -/
theorem tendsto_pfq_cons_lower (hb : LowerAdmissible m (1 / 2) B) (hx : X.IsHermitian)
    (hp : A.length ≤ B.length ∨
      A.length = B.length + 1 ∧ (1 + X).PosDef ∧ (1 - X).PosDef) :
    Tendsto (fun t : ℝ => pfq A (↑t :: B) (t • X)) atTop (𝓝 (pfq A B X)) := by
  sorry

/-- Laplace integration turns Kummer's function into the Gauss function. -/
theorem laplace_kummer {b c : ℂ} (a : ℂ) (hc : LowerAdmissible m (1 / 2) [c])
    (hb : GammaConvergent m b) {S Y : Mat m} (hs : S.PosDef) (hy : Y.PosSemidef)
    (hlt : (S - Y).PosDef) :
    HasIntegralOn (cone m) (fun T => etr (-(S * T)) * detPow T (b - dimDivRank m) *
      kummer a c (sqrtConj T Y))
      (coneGamma m b * detPow S (-b) * pfq [a, b] [c] (sqrtConj S⁻¹ Y)) := by
  have h := (laplace_pfq (A := [a]) hb hc hs hy (Or.inr ⟨rfl, hlt⟩)).const_mul (coneGamma m b)
  rw [pfq_perm (List.Perm.swap a b []) List.Perm.rfl, ← mul_assoc] at h
  refine h.congr_symm fun T => ?_
  rw [riesz_def, kummer_def]
  field_simp [hb.coneGamma_ne_zero]

end SFMAT
