module

public import SFMAT.Recurrences.Integrals

/-!
# Laplace and Sonine integrals of Bessel functions

## Main results

* `SFMAT.laplace_besselJ`: the Laplace transform of `besselJ b (X^(1/2) Y X^(1/2))` against the
  Riesz density is `(det S) ^ (-b) etr (-S⁻¹ Y)`.
* `SFMAT.besselJ_sonine`: Sonine's integral, the beta average that raises the Bessel parameter
  from `b` to `b + u`. It is a case of `SFMAT.beta_pfq`.

## References

* Herz, *Bessel functions of matrix argument*.
-/

public noncomputable section

namespace SFMAT

variable {m : ℕ} {b u : ℂ} {S Y : Mat m}

/-- The Laplace transform of a normalized Bessel function against the Riesz density of the same
parameter is an exponential. -/
theorem laplace_besselJ (hb : GammaConvergent m b) (hs : S.PosDef) (hy : Y.PosSemidef) :
    HasIntegralOn (cone m) (fun X => etr (-(S * X)) * besselJ b (sqrtConj X Y) * riesz b X)
      (detPow S (-b) * etr (-(S⁻¹ * Y))) := by
  sorry

/-- Sonine's integral: the beta average raises the Bessel parameter. -/
theorem besselJ_sonine (hb : GammaConvergent m b) (hu : GammaConvergent m u)
    (hy : Y.IsHermitian) :
    HasIntegralOn (interval (1 : Mat m)) (fun X => betaKernel b u X * besselJ b (sqrtConj X Y))
      (besselJ (b + u) Y) := by
  have h := beta_pfq (A := []) hb hu hb.lowerAdmissible hy.neg (Nat.zero_le _)
  rw [pfq_perm List.Perm.rfl (List.Perm.swap b (b + u) []), pfq_cons_cons _ _ hb.lowerAdmissible,
    ← besselJ_def] at h
  refine h.congr_symm fun X => ?_
  rw [besselJ_def, sqrtConj_neg]

end SFMAT
