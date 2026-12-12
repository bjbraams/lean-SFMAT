module

public import SFMAT.Distributions.Basic
public import SFMAT.Hypergeometric.Basic
public import SFMAT.Basic.Frames

/-!
# Noncentral transforms, the sum and ratio of gamma matrices, and projection averages

## Main results

* `SFMAT.noncentral_laplace`: the Laplace transform of the noncentral gamma density.
* `SFMAT.gamma_sum_ratio`: under `X = T^(1/2) U T^(1/2)`, `Y = T^(1/2) (1 - U) T^(1/2)` the joint
  gamma density, with the Jacobian `(det T) ^ ((m + 1) / 2)`, factors into a gamma density in the
  sum `T` and a beta density in the ratio `U`.
* `SFMAT.projection_normalizer`: the exponential moment of a uniform orthogonal projection of
  rank `m`.

## References

* Muirhead, *Aspects of Multivariate Statistical Theory*, Chapter 3.
-/

public noncomputable section

namespace SFMAT

open MeasureTheory Matrix

variable {m : ℕ} {a b : ℝ} {C S H : Mat m}

/-- The Laplace transform of the noncentral gamma density at unit scale, including the
normalization at `S = 0`. -/
theorem noncentral_laplace (ha : GammaConvergent m a) (hh : H.PosSemidef) (hs : S.PosSemidef) :
    HasIntegralOn (cone m) (fun X => etr (-(S * X)) * etr (-X - H) *
      besselJ a (-(sqrtConj X H)) * riesz a X)
      (detPow (1 + S) (-↑a) * etr (-H + H * (1 + S)⁻¹)) := by
  sorry

/-- The joint density of two gamma matrices of common scale, written in the sum `T` and the
symmetric ratio `U`, factors into a gamma density and a beta density. -/
theorem gamma_sum_ratio (ha : GammaConvergent m a) (hb : GammaConvergent m b) (hc : C.PosDef)
    {T U : Mat m} (ht : T.PosDef) (hu : U.PosDef) (hv : (1 - U).PosDef) :
    gammaDensity a C (sqrtConj T U) * gammaDensity b C (sqrtConj T (1 - U)) *
        detPow T (dimDivRank m) =
      gammaDensity (a + b) C T * betaKernel a b U := by
  have hC := hc.det_pos.ne'
  have hT := ht.det_pos.ne'
  have hetr : etr (-(C⁻¹ * sqrtConj T U)) * etr (-(C⁻¹ * sqrtConj T (1 - U))) =
      etr (-(C⁻¹ * T)) := by
    rw [← etr_add, ← neg_add, ← mul_add, sqrtConj_add_sqrtConj_one_sub ht.posSemidef]
  have hCab : detPow C (-↑(a + b)) = detPow C (-↑a) * detPow C (-↑b) := by
    rw [← detPow_add hC, Complex.ofReal_add, neg_add]
  have hTab : detPow T (↑(a + b) - dimDivRank m) = detPow T (↑a - dimDivRank m) *
      detPow T (↑b - dimDivRank m) * detPow T (dimDivRank m) := by
    rw [← detPow_add hT, ← detPow_add hT]
    congr 1
    push_cast
    ring
  rw [gammaDensity_def, gammaDensity_def, gammaDensity_def, riesz_def, riesz_def, riesz_def,
    betaKernel_def, coneBeta_def, detPow_sqrtConj ht.posSemidef hu.posSemidef,
    detPow_sqrtConj ht.posSemidef hv.posSemidef, hCab, hTab, ← hetr, Complex.ofReal_add]
  field_simp [ha.coneGamma_ne_zero, hb.coneGamma_ne_zero, coneGamma_add_ne_zero ha hb]

/-- The exponential moment of a uniform orthogonal projection of rank `m` is a two-argument
hypergeometric function. -/
theorem projection_normalizer {l : ℕ} (h : m ≤ l) {B : Mat l} (hb : B.IsHermitian) :
    HasIntegral (orthogonalHaar l) (fun U => etr (B * (frame h U * (frame h U)ᵀ)))
      (pfq₂ [] [] B (diagonal fun i => if i.val < m then 1 else 0)) := by
  sorry

end SFMAT
