module

public import SFMAT.Basic.Powers
public import SFMAT.Basic.SecondKind

/-!
# Spherical transform of invariant functions

The convolution uses congruence by the inverse square root and invariant
volume (Faraut and Korányi, Analysis on Symmetric Cones, Chapter XIV).
-/

public noncomputable section

namespace SFMAT

open Matrix

variable {m : ℕ}

/-- Continuous radial function on the symmetric space with compact support in the cone. -/
def RadialCompact (f : Mat m → ℂ) : Prop :=
  Continuous (fun X : SymMatrix m => f X) ∧
    HasCompactSupport (fun X : SymMatrix m => f X) ∧
    tsupport (fun X : SymMatrix m => f X) ⊆ cone m ∧
    ∀ X : Mat m, X.PosDef → ∀ U : orthogonalGroup (Fin m) ℝ,
      f ((U : Mat m) * X * (U : Mat m)ᵀ) = f X

/-- The support lies inside the cone and orthogonal conjugation preserves values. -/
theorem RadialCompact_iff (f : Mat m → ℂ) :
    RadialCompact f ↔
      Continuous (fun X : SymMatrix m => f X) ∧
        HasCompactSupport (fun X : SymMatrix m => f X) ∧
        tsupport (fun X : SymMatrix m => f X) ⊆ cone m ∧
        ∀ X : Mat m, X.PosDef → ∀ U : orthogonalGroup (Fin m) ℝ,
          f ((U : Mat m) * X * (U : Mat m)ᵀ) = f X := Iff.rfl

/-- Invariant convolution on the cone. -/
def radialConv (f g : Mat m → ℂ) (X : Mat m) : ℂ :=
  coneIntegral fun Y => f Y * g (sand Y⁻¹ X) * detPow Y (-halfDim m)

/-- The inverse square root acts on the argument of the second factor. -/
theorem radialConv_def (f g : Mat m → ℂ) (X : Mat m) :
    radialConv f g X =
      coneIntegral fun Y => f Y * g (sand Y⁻¹ X) * detPow Y (-halfDim m) := by
  unfold radialConv
  rfl

/-- Spherical transform evaluated at a vector of complex powers. -/
def sphericalTransform (f : Mat m → ℂ) (s : Fin m → ℂ) : ℂ :=
  coneIntegral fun X => f X * sphericalMean s X * detPow X (-halfDim m)

/-- The spherical mean is integrated with invariant volume. -/
theorem sphericalTransform_def (f : Mat m → ℂ) (s : Fin m → ℂ) :
    sphericalTransform f s =
      coneIntegral fun X => f X * sphericalMean s X * detPow X (-halfDim m) := by
  unfold sphericalTransform
  rfl

/-- The spherical transform turns invariant convolution into multiplication. -/
theorem sphericalTransform_star [NeZero m] {f g : Mat m → ℂ}
    (hf : RadialCompact f) (hg : RadialCompact g) (s : Fin m → ℂ) :
    EvalOn (cone m) (fun X => radialConv f g X * sphericalMean s X * detPow X (-halfDim m))
      (sphericalTransform f s * sphericalTransform g s) := by
  sorry

end SFMAT
