module

public import SFMAT.Distributions.Gamma
public import SFMAT.Integration.Spectral
public import Mathlib.MeasureTheory.Measure.Prod

/-!
# Characterizations of matrix gamma laws

## Main results

* `SFMAT.exists_gamma_probability_iff`: the Laplace transform `det (1 + S) ^ (-a)` belongs to a
  probability measure on the closed cone exactly for `a` in the Gindikin set
  `{0, 1 / 2, …, (m - 1) / 2} ∪ ((m - 1) / 2, ∞)`.
* `SFMAT.gamma_beta_independent`: for independent gamma matrices of common scale the sum is
  independent of the symmetric ratio, which has a beta law.
* `SFMAT.gamma_spectrum` and `SFMAT.gamma_spectrum_mass`: the density of the unordered
  eigenvalues of a gamma matrix.

## References

* Muirhead, *Aspects of Multivariate Statistical Theory*, Chapter 3.
* Faraut and Korányi, *Analysis on Symmetric Cones*, Chapter VII, for the Gindikin set.
-/

public noncomputable section

namespace SFMAT

open MeasureTheory Matrix

variable {m : ℕ} {a b : ℝ} {C : Mat m}

/-- The gamma Laplace transform `det (1 + S) ^ (-a)` is that of a probability measure on the
closed cone exactly on the Gindikin set: the half-integers `j / 2` with `j < m` and the
convergence half-line. -/
theorem exists_gamma_probability_iff [NeZero m] (a : ℝ) :
    (∃ μ : Measure (SymMatrix m), IsProbabilityMeasure μ ∧
      (∀ᵐ (X : SymMatrix m) ∂μ, (X : Mat m).PosSemidef) ∧
      ∀ S : Mat m, S.PosSemidef →
        HasIntegral μ (fun X => etr (-(S * (X : Mat m)))) (detPow (1 + S) (-↑a))) ↔
      (∃ j : Fin m, a = (j.val : ℝ) / 2) ∨ GammaConvergent m a := by
  sorry

/-- For independent gamma matrices of common scale the sum is independent of the symmetric ratio:
tested against bounded continuous functions, the joint integral is the product of a gamma and a
beta integral. -/
theorem gamma_beta_independent (ha : GammaConvergent m a) (hb : GammaConvergent m b)
    (hc : C.PosDef) (f g : Mat m → ℂ) (hf : Continuous f) (hg : Continuous g)
    (hfb : ∀ X, ‖f X‖ ≤ 1) (hgb : ∀ X, ‖g X‖ ≤ 1) :
    ∃ u v : ℂ, HasIntegralOn (cone m) (fun T => f T * gammaDensity (a + b) C T) u ∧
      HasIntegralOn (interval (1 : Mat m)) (fun U => g U * betaKernel a b U) v ∧
      HasIntegral (((TauCeti.symmetricLebesgue m).restrict (cone m)).prod
          ((TauCeti.symmetricLebesgue m).restrict (cone m))) (fun p =>
        f (p.1 + p.2 : Mat m) * g (sqrtConj (p.1 + p.2 : Mat m)⁻¹ p.1) *
          gammaDensity a C p.1 * gammaDensity b C p.2)
        (u * v) := by
  sorry

/-- The density of the unordered eigenvalues of a gamma matrix: against bounded continuous
invariant functions, the spectral integral and the matrix integral agree. -/
theorem gamma_spectrum (ha : GammaConvergent m a) (hc : C.PosDef) (f : Mat m → ℂ)
    (hf : Continuous f) (hb : ∀ X, ‖f X‖ ≤ 1)
    (hi : ∀ X : Mat m, X.PosDef → ∀ U : orthogonalGroup (Fin m) ℝ,
      f ((U : Mat m) * X * (U : Mat m)ᵀ) = f X) :
    ∃ z, HasIntegralOn (cone m) (fun X => f X * gammaDensity a C X) z ∧
      HasIntegral (volume.restrict {x : Fin m → ℝ | ∀ i, 0 < x i})
        (fun x => f (diagonal x) * spectralConstant m * |vandermonde x| *
          detPow (diagonal x) (↑a - dimDivRank m) / (coneGamma m a * detPow C a) *
          pfq₂ [] [] (-(diagonal x)) C⁻¹) z := by
  sorry

/-- The density of the unordered eigenvalues of a gamma matrix has total mass one. -/
theorem gamma_spectrum_mass (ha : GammaConvergent m a) (hc : C.PosDef) :
    HasIntegral (volume.restrict {x : Fin m → ℝ | ∀ i, 0 < x i})
      (fun x => (spectralConstant m : ℂ) * |vandermonde x| *
        detPow (diagonal x) (↑a - dimDivRank m) / (coneGamma m a * detPow C a) *
        pfq₂ [] [] (-(diagonal x)) C⁻¹) 1 := by
  obtain ⟨z, hz, hs⟩ := gamma_spectrum ha hc (fun _ => 1) continuous_const (fun _ => by simp)
    (fun _ _ _ => rfl)
  have h1 := (gammaDensity_laplace ha hc PosSemidef.zero).congr_symm
    (g := fun X => 1 * gammaDensity a C X) fun X => by
      rw [zero_mul, neg_zero, etr_zero, mul_one, one_mul]
  rw [mul_zero, add_zero, detPow_one] at h1
  rw [← hz.unique h1]
  exact hs.congr_ae (Filter.Eventually.of_forall fun x => by simp only [one_mul])

end SFMAT
