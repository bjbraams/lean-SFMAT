module

public import SFMAT.Distributions.Gamma
public import SFMAT.Integration.Spectral

/-!
# Probability characterizations on the real cone

Laplace transforms, independent sum and ratio, and spectral tests for
gamma laws (Muirhead, Aspects of Multivariate Statistical Theory, Chapter 3).
-/

public noncomputable section

namespace SFMAT

open MeasureTheory Matrix

variable {m : ℕ} [NeZero m] {a b : ℝ} {C : Mat m}

/-- The gamma Laplace transform is realized by a probability on the closed cone
exactly at the discrete half-steps and in the open density range. -/
theorem gamma_probability_iff (m : ℕ) [NeZero m] (a : ℝ) :
    (∃ μ : Measure (SymMatrix m), IsProbabilityMeasure μ ∧
      (∀ᵐ (X : SymMatrix m) ∂μ, (X : Mat m).PosSemidef) ∧
      ∀ S : Mat m, S.PosSemidef →
        Eval μ (fun X => etr (-(S * (X : Mat m)))) (detPow (1 + S) (-↑a))) ↔
      (∃ j : Fin m, a = (j.val : ℝ) / 2) ∨ Good m a := by
  sorry

/-- Independent gamma inputs of common scale give a gamma sum independent of
the symmetric beta ratio, tested against bounded continuous functions. -/
theorem gamma_beta_independent (ha : Good m a) (hb : Good m b) (hc : C.PosDef)
    (f g : Mat m → ℂ) (hf : Continuous f) (hg : Continuous g)
    (hfb : ∀ X, ‖f X‖ ≤ 1) (hgb : ∀ X, ‖g X‖ ≤ 1) :
    let μ := (TauCeti.symmetricLebesgue m).restrict (cone m)
    ∃ u v : ℂ, EvalOn (cone m) (fun T => f T * gammaDensity (a + b) C T) u ∧
      EvalOn (interval (1 : Mat m)) (fun U => g U * betaKernel a b U) v ∧
      Eval (μ.prod μ) (fun p =>
        let X : Mat m := p.1
        let Y : Mat m := p.2
        f (X + Y) * g (sand (X + Y)⁻¹ X) * gammaDensity a C X * gammaDensity b C Y)
        (u * v) := by
  sorry

/-- Against bounded conjugation-invariant tests, the unordered eigenvalue density
and the full matrix gamma law give the same integral. -/
theorem gamma_spectrum (ha : Good m a) (hc : C.PosDef) (f : Mat m → ℂ)
    (hf : Continuous f) (hb : ∀ X, ‖f X‖ ≤ 1)
    (hi : ∀ X : Mat m, X.PosDef → ∀ U : orthogonalGroup (Fin m) ℝ,
      f ((U : Mat m) * X * (U : Mat m)ᵀ) = f X) :
    ∃ z, EvalOn (cone m) (fun X => f X * gammaDensity a C X) z ∧
      Eval (volume.restrict {x : Fin m → ℝ | ∀ i, 0 < x i})
        (fun x => f (diagonal x) * spectralConstant m * |vandermonde x| *
          detPow (diagonal x) (↑a - halfDim m) / (gamma m a * detPow C a) *
          pfq₂ [] [] (-(diagonal x)) C⁻¹) z := by
  sorry

end SFMAT
