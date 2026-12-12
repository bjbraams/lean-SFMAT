module

public import SFMAT.Basic.Cone
public import SFMAT.Basic.Parameters
public import Mathlib.Topology.Algebra.Star.Unitary
import Mathlib.Basic.Real.Star
import Mathlib.Data.Fin.SuccPred
import Mathlib.LinearAlgebra.Matrix.ConjTranspose

/-!
# Orthogonal averages and zonal polynomials

The compactness argument and Haar normalization are adapted from
DLMF.MatrixArgument.Basic (§35.1, §35.4). The value at the identity uses the two
Jack hook products at parameter two (Stanley, Some combinatorial properties of
Jack symmetric functions). Normalized Haar measure has total mass one, the empty
diagram has spherical value one, and every spherical polynomial equals one at
the identity.
-/

public noncomputable section

namespace SFMAT

open MeasureTheory Matrix Finset

variable {m : ℕ}

/-- Compactness of the orthogonal group by the entry bound, following
DLMF.MatrixArgument.instCompactSpaceOrthogonalGroup. -/
theorem compactSpace_orthogonalGroup (m : ℕ) :
    CompactSpace (orthogonalGroup (Fin m) ℝ) := by
  refine isCompact_iff_compactSpace.mp ?_
  have hK : IsCompact ((Set.pi Set.univ fun _ : Fin m =>
      Set.pi Set.univ fun _ : Fin m => Set.Icc (-1 : ℝ) 1) : Set (Mat m)) :=
    isCompact_univ_pi fun _ => isCompact_univ_pi fun _ => isCompact_Icc
  refine hK.of_isClosed_subset (isClosed_unitary (R := Mat m)) ?_
  intro U hU i _ j _
  have h := entry_norm_bound_of_unitary hU i j
  rw [Real.norm_eq_abs] at h
  exact abs_le.mp h

attribute [local instance] compactSpace_orthogonalGroup

/-- Haar probability on the orthogonal group, as in DLMF §35.1. -/
def orthogonalHaar (m : ℕ) : Measure (orthogonalGroup (Fin m) ℝ) :=
  Measure.haarMeasure ⊤

/-- The entire compact group is the normalizing set. -/
theorem orthogonalHaar_def (m : ℕ) :
    orthogonalHaar m =
      Measure.haarMeasure ⊤ := by
  unfold orthogonalHaar
  rfl

/-- Leading principal minor of order i + 1. -/
def minor (X : Mat m) (i : Fin m) : ℝ :=
  (X.submatrix (Fin.castLE i.isLt) (Fin.castLE i.isLt)).det

/-- Both index maps select the same initial segment. -/
theorem minor_def (X : Mat m) (i : Fin m) :
    minor X i =
      (X.submatrix (Fin.castLE i.isLt) (Fin.castLE i.isLt)).det := by
  unfold minor
  rfl

/-- Generalized power for a partition, with a zero after the final row. -/
def principalPower (κ : Fin m → ℕ) (X : Mat m) : ℝ :=
  ∏ i, minor X i ^ (κ i - if h : i.val + 1 < m then κ ⟨i.val + 1, h⟩ else 0)

/-- Adjacent row differences give the exponents of the leading minors. -/
theorem principalPower_def (κ : Fin m → ℕ) (X : Mat m) :
    principalPower κ X =
      ∏ i, minor X i ^ (κ i - if h : i.val + 1 < m then κ ⟨i.val + 1, h⟩ else 0) := by
  unfold principalPower
  rfl

/-- Spherical polynomial obtained by averaging the principal power (DLMF §35.4). -/
def spherical (κ : Fin m → ℕ) (X : Mat m) : ℂ :=
  ∫ U, (principalPower κ ((U : Mat m) * X * (U : Mat m)ᵀ) : ℂ) ∂orthogonalHaar m

/-- Average the principal power over the conjugacy orbit. -/
theorem spherical_def (κ : Fin m → ℕ) (X : Mat m) :
    spherical κ X =
      ∫ U, (principalPower κ ((U : Mat m) * X * (U : Mat m)ᵀ) : ℂ) ∂orthogonalHaar m := by
  unfold spherical
  rfl

/-- Product of both Jack hook factors over the boxes of a partition. -/
def hooks (α : ℂ) (κ : Fin m → ℕ) : ℂ :=
  ∏ i, ∏ j ∈ range (κ i),
    let arm : ℂ := ↑(κ i - (j + 1))
    let leg : ℂ := ↑(univ.filter fun t => i < t ∧ j < κ t).card
    (α * arm + leg + 1) * (α * (arm + 1) + leg)

/-- The arm and leg lengths count boxes strictly to the right and below. -/
theorem hooks_def (α : ℂ) (κ : Fin m → ℕ) :
    hooks α κ =
      ∏ i, ∏ j ∈ range (κ i),
        let arm : ℂ := ↑(κ i - (j + 1))
        let leg : ℂ := ↑(univ.filter fun t => i < t ∧ j < κ t).card
        (α * arm + leg + 1) * (α * (arm + 1) + leg) := by
  unfold hooks
  rfl

/-- Trace normalization at the identity for real zonal polynomials. -/
def zonalMass (κ : Fin m → ℕ) : ℂ :=
  4 ^ (∑ i, κ i) * (∑ i, κ i).factorial * shifted (1 / 2) (m / 2 : ℂ) κ / hooks 2 κ

/-- The identity value uses the hook formula with Jack parameter two. -/
theorem zonalMass_def (κ : Fin m → ℕ) :
    zonalMass κ =
      4 ^ (∑ i, κ i) * (∑ i, κ i).factorial * shifted (1 / 2) (m / 2 : ℂ) κ / hooks 2 κ := by
  unfold zonalMass
  rfl

/-- Zonal polynomial in the C normalization. -/
def zonal (κ : Fin m → ℕ) (X : Mat m) : ℂ := zonalMass κ * spherical κ X

/-- The spherical polynomial is scaled by the identity value. -/
theorem zonal_def (κ : Fin m → ℕ) (X : Mat m) :
    zonal κ X =
      zonalMass κ * spherical κ X := by
  unfold zonal
  rfl

/-- Haar measure of the orthogonal group is the probability normalization. -/
theorem orthogonalHaar_univ (m : ℕ) : orthogonalHaar m Set.univ = 1 := by
  have : CompactSpace (orthogonalGroup (Fin m) ℝ) := compactSpace_orthogonalGroup m
  have : Nonempty (orthogonalGroup (Fin m) ℝ) := ⟨1⟩
  rw [orthogonalHaar_def]
  exact Measure.haarMeasure_self

/-- A constant function integrates to itself against normalized Haar measure. -/
theorem integral_orthogonalHaar_const (m : ℕ) (c : ℂ) :
    ∫ _ : orthogonalGroup (Fin m) ℝ, c ∂orthogonalHaar m = c := by
  rw [integral_const, measureReal_def, orthogonalHaar_univ, ENNReal.toReal_one, one_smul]

/-- Every leading principal minor of the identity equals one. -/
theorem minor_one (i : Fin m) : minor (1 : Mat m) i = 1 := by
  rw [minor_def]
  have hsub : ((1 : Mat m).submatrix (Fin.castLE i.isLt) (Fin.castLE i.isLt)) = 1 := by
    ext a b
    simp [Matrix.submatrix_apply, Matrix.one_apply, Fin.castLE_inj]
  rw [hsub, det_one]

/-- Every principal power of the identity equals one. -/
theorem principalPower_one (κ : Fin m → ℕ) : principalPower κ (1 : Mat m) = 1 := by
  rw [principalPower_def]
  exact Finset.prod_eq_one fun i _ => by rw [minor_one, one_pow]

/-- The empty diagram has principal power one at every matrix. -/
theorem principalPower_zero (X : Mat m) : principalPower (0 : Fin m → ℕ) X = 1 := by
  rw [principalPower_def]
  refine Finset.prod_eq_one fun i _ => ?_
  simp [pow_zero]

/-- The empty diagram has spherical polynomial one. -/
theorem spherical_zero (X : Mat m) : spherical (0 : Fin m → ℕ) X = 1 := by
  rw [spherical_def]
  simp_rw [principalPower_zero, Complex.ofReal_one, integral_orthogonalHaar_const]

/-- At the identity every spherical polynomial equals one. -/
theorem spherical_one (κ : Fin m → ℕ) : spherical κ (1 : Mat m) = 1 := by
  rw [spherical_def]
  have horth : ∀ U : orthogonalGroup (Fin m) ℝ, (U : Mat m) * (U : Mat m)ᵀ = 1 := by
    intro U
    have hmem : (U : Mat m) ∈ unitary (Mat m) := by
      simpa only [orthogonalGroup, unitaryGroup] using U.property
    have hU : (U : Mat m) * star (U : Mat m) = 1 := (Unitary.mem_iff.mp hmem).2
    simpa [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial] using hU
  simp_rw [mul_one, horth, principalPower_one, Complex.ofReal_one, integral_orthogonalHaar_const]

/-- An empty diagram has hook product one. -/
theorem hooks_zero (α : ℂ) : hooks α (0 : Fin m → ℕ) = 1 := by
  simp [hooks_def]

/-- The empty diagram has trace normalization one. -/
theorem zonalMass_zero : zonalMass (0 : Fin m → ℕ) = 1 := by
  rw [zonalMass_def, hooks_zero, shifted_zero]
  simp

/-- The empty diagram has zonal polynomial one. -/
theorem zonal_zero (X : Mat m) : zonal (0 : Fin m → ℕ) X = 1 := by
  rw [zonal_def, zonalMass_zero, spherical_zero, one_mul]

end SFMAT
