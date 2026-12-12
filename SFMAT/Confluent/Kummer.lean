module

public import SFMAT.Recurrences.Integrals
public import SFMAT.Hypergeometric.Convergence

/-!
# Kummer's transformation and beta integral

## Main results

* `SFMAT.kummer_transform`: `₁F₁(a; c; X) = etr X ₁F₁(c - a; c; -X)`.
* `SFMAT.kummer_integral`: `₁F₁(a; c; X)` is the beta average of `etr (U X)`. It is the case
  `A = B = []` of `SFMAT.beta_pfq`.

## References

* DLMF §35.6.
-/

public noncomputable section

namespace SFMAT

variable {m : ℕ} {a c : ℂ} {X : Mat m}

/-- Kummer's transformation exchanges the upper parameter with its complement. -/
theorem kummer_transform (hc : LowerAdmissible m (1 / 2) [c]) (a : ℂ) (hx : X.IsHermitian) :
    kummer a c X = etr X * kummer (c - a) c (-X) := by
  sorry

/-- Kummer's function is the beta average of a trace exponential. -/
theorem kummer_integral (ha : GammaConvergent m a) (hb : GammaConvergent m (c - a))
    (hx : X.IsHermitian) :
    HasIntegralOn (interval (1 : Mat m)) (fun U => betaKernel a (c - a) U * etr (U * X))
      (kummer a c X) := by
  have h := beta_pfq (A := []) ha hb (lowerAdmissible_nil m _) hx le_rfl
  rw [add_sub_cancel, ← kummer_def] at h
  refine h.congr_on (measurableSet_interval 1) fun U hU => ?_
  have hU : (U : Mat m).PosSemidef := ((mem_interval 1 U).mp hU).1.posSemidef
  rw [pfq_def, (hasSum_pfqTerm_etr (isHermitian_sqrtConj _ hx)).tsum_eq, etr_def, etr_def,
    trace_sqrtConj hU]

end SFMAT
