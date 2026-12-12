module

public import SFMAT.Laguerre.Basic

/-!
# The Hankel transform on the Riesz Hilbert space

## Main results

* `SFMAT.exists_hankel`: for `m < b` the Hankel integral with kernel
  `besselJ b (X^(1/2) Y X^(1/2))` on continuous functions compactly supported in the cone extends
  to a unitary involution of `SFMAT.ConeL2 m b`.

## References

* Herz, *Bessel functions of matrix argument*.
-/

public noncomputable section

namespace SFMAT

open MeasureTheory

variable {m : ℕ}

/-- The Hankel transform: a unitary involution of the Riesz Hilbert space that is given by the
Hankel integral on continuous functions compactly supported in the cone. -/
theorem exists_hankel {b : ℝ} (hb : (m : ℝ) < b) :
    ∃ U : ConeL2 m b ≃ₗᵢ[ℂ] ConeL2 m b, Function.Involutive U ∧
      ∀ f : SymMatrix m → ℂ, Continuous f → HasCompactSupport f → tsupport f ⊆ cone m →
        ∃ hf : MemLp f 2 (rieszMeasure m b),
          ∀ᵐ (Y : SymMatrix m) ∂rieszMeasure m b,
            HasIntegral (rieszMeasure m b) (fun X => besselJ b (sqrtConj (X : Mat m) Y) * f X)
              (U (hf.toLp f) Y) := by
  sorry

end SFMAT
