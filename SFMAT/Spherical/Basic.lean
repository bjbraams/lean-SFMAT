module

public import SFMAT.Zonal.Basic
public import SFMAT.Cone.Basic

/-!
# Spherical functions of the real cone

## Main definitions

* `SFMAT.sphericalMean s X = ∫ vectorPower s (U X Uᵀ) dU`: the spherical function with complex
  exponent vector `s`.
* `SFMAT.RadialCompact f`: `f` is continuous, compactly supported inside the cone and invariant
  under orthogonal conjugation.
* `SFMAT.radialConvolution f g X = ∫_{Y > 0} f(Y) g(Y^(-1/2) X Y^(-1/2)) (det Y) ^ (-p) dY`, with
  `p = (m + 1) / 2`: the convolution for the invariant measure of the cone.
* `SFMAT.sphericalTransform f s = ∫_{X > 0} f(X) φₛ(X) (det X) ^ (-p) dX`.

## Main results

* `SFMAT.sphericalMean_one`: the normalization at the identity.
* `SFMAT.sphericalMean_natCast`: for natural exponents from a partition the spherical function
  is the spherical polynomial, at every matrix.

## References

* Faraut and Korányi, *Analysis on Symmetric Cones*, Chapters XI and XIV.
-/

public noncomputable section

namespace SFMAT

open Matrix

variable {m : ℕ}

/-- The spherical function of the cone with exponent vector `s`: the orthogonal average of the
generalized power (Faraut and Korányi, Chapter XIV). -/
def sphericalMean (s : Fin m → ℂ) (X : Mat m) : ℂ :=
  ∫ U, vectorPower s ((U : Mat m) * X * (U : Mat m)ᵀ) ∂orthogonalHaar m

/-- The defining formula of `sphericalMean`. -/
theorem sphericalMean_def (s : Fin m → ℂ) (X : Mat m) :
    sphericalMean s X = ∫ U, vectorPower s ((U : Mat m) * X * (U : Mat m)ᵀ) ∂orthogonalHaar m :=
  (rfl)

/-- The spherical function equals one at the identity for every exponent vector. -/
@[simp] theorem sphericalMean_one (s : Fin m → ℂ) : sphericalMean s 1 = 1 := by
  simp [sphericalMean_def, orthogonal_mul_transpose]

/-- For natural exponents from an antitone vector the spherical function is the spherical
polynomial, at every matrix. -/
theorem sphericalMean_natCast {κ : Fin m → ℕ} (hκ : Antitone κ) (X : Mat m) :
    sphericalMean (fun i => κ i) X = spherical κ X := by
  simp only [sphericalMean_def, spherical_def, vectorPower_natCast hκ]

/-- `f` is continuous on the symmetric matrices, compactly supported inside the cone, and
invariant under orthogonal conjugation on the cone. -/
def RadialCompact (f : Mat m → ℂ) : Prop :=
  Continuous (fun X : SymMatrix m => f X) ∧
    HasCompactSupport (fun X : SymMatrix m => f X) ∧
    tsupport (fun X : SymMatrix m => f X) ⊆ cone m ∧
    ∀ X : Mat m, X.PosDef → ∀ U : orthogonalGroup (Fin m) ℝ,
      f ((U : Mat m) * X * (U : Mat m)ᵀ) = f X

/-- The defining conditions of `RadialCompact`. -/
theorem radialCompact_iff (f : Mat m → ℂ) :
    RadialCompact f ↔
      Continuous (fun X : SymMatrix m => f X) ∧
        HasCompactSupport (fun X : SymMatrix m => f X) ∧
        tsupport (fun X : SymMatrix m => f X) ⊆ cone m ∧
        ∀ X : Mat m, X.PosDef → ∀ U : orthogonalGroup (Fin m) ℝ,
          f ((U : Mat m) * X * (U : Mat m)ᵀ) = f X := Iff.rfl

/-- The convolution on the cone for the invariant measure `(det Y) ^ (-p) dY`. -/
def radialConvolution (f g : Mat m → ℂ) (X : Mat m) : ℂ :=
  coneIntegral fun Y => f Y * g (sqrtConj Y⁻¹ X) * detPow Y (-dimDivRank m)

/-- The defining formula of `radialConvolution`. -/
theorem radialConvolution_def (f g : Mat m → ℂ) (X : Mat m) :
    radialConvolution f g X =
      coneIntegral fun Y => f Y * g (sqrtConj Y⁻¹ X) * detPow Y (-dimDivRank m) := (rfl)

/-- The spherical transform of `f` at the exponent vector `s`, for the invariant measure. -/
def sphericalTransform (f : Mat m → ℂ) (s : Fin m → ℂ) : ℂ :=
  coneIntegral fun X => f X * sphericalMean s X * detPow X (-dimDivRank m)

/-- The defining formula of `sphericalTransform`. -/
theorem sphericalTransform_def (f : Mat m → ℂ) (s : Fin m → ℂ) :
    sphericalTransform f s =
      coneIntegral fun X => f X * sphericalMean s X * detPow X (-dimDivRank m) := (rfl)

end SFMAT
