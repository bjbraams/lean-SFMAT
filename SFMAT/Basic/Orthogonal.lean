module

public import SFMAT.Cone.Basic
public import Mathlib.MeasureTheory.Measure.Haar.Basic
public import TauCeti.Topology.Algebra.UnitaryGroup
public import Mathlib.LinearAlgebra.Matrix.Permutation
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Function.LocallyIntegrable
import Mathlib.Topology.Instances.Matrix
import Mathlib.Topology.Algebra.Support

/-!
# Haar probability on the orthogonal group

Orthogonal averages are the basic tool for zonal and spherical polynomials. This file defines
the Haar probability measure on the orthogonal group and collects the invariance facts for the
conjugation `X ↦ U X Uᵀ` that the averaging arguments use.

## Main definitions

* `SFMAT.orthogonalHaar m`: Haar probability measure on the orthogonal group of size `m`.

## Main results

* `SFMAT.orthogonal_mul_transpose`, `SFMAT.det_orthogonal_conj` and
  `SFMAT.trace_orthogonal_conj`: orthogonal conjugation preserves the identity, the determinant
  and the trace.
* `SFMAT.integral_orthogonal_conj_apply_self_eq`: every diagonal entry of `U X Uᵀ` has Haar
  average `tr X / m`.

## References

* DLMF §35.1. Compactness of the orthogonal group is TauCeti's instance for unitary groups. The
  normalized Haar measure and the orthogonal average follow Bastiaan J Braams,
  `lean-DLMF/DLMF/MatrixArgument/Basic.lean` (see `CREDITS.md`).
-/

public noncomputable section

namespace SFMAT

open MeasureTheory Matrix

variable {m : ℕ}

/-- Haar probability measure on the orthogonal group (DLMF §35.1). -/
def orthogonalHaar (m : ℕ) : Measure (orthogonalGroup (Fin m) ℝ) :=
  Measure.haarMeasure ⊤

/-- The defining formula of `orthogonalHaar`: Haar measure normalized on the whole group. -/
theorem orthogonalHaar_def (m : ℕ) : orthogonalHaar m = Measure.haarMeasure ⊤ := (rfl)

instance (m : ℕ) : (orthogonalHaar m).IsHaarMeasure := by
  rw [orthogonalHaar_def]
  infer_instance

/-- The orthogonal group has total Haar mass one. -/
theorem orthogonalHaar_univ (m : ℕ) : orthogonalHaar m Set.univ = 1 := by
  rw [orthogonalHaar_def]
  exact Measure.haarMeasure_self

instance (m : ℕ) : IsProbabilityMeasure (orthogonalHaar m) :=
  ⟨orthogonalHaar_univ m⟩

/-- An orthogonal matrix times its transpose is the identity. -/
theorem orthogonal_mul_transpose (U : orthogonalGroup (Fin m) ℝ) :
    (U : Mat m) * (U : Mat m)ᵀ = 1 :=
  (mem_orthogonalGroup_iff (Fin m) ℝ).mp U.2

/-- The transpose of an orthogonal matrix times the matrix is the identity. -/
theorem transpose_mul_orthogonal (U : orthogonalGroup (Fin m) ℝ) :
    (U : Mat m)ᵀ * (U : Mat m) = 1 :=
  (mem_orthogonalGroup_iff' (Fin m) ℝ).mp U.2

/-- Orthogonal conjugation preserves the determinant. -/
theorem det_orthogonal_conj (U : orthogonalGroup (Fin m) ℝ) (X : Mat m) :
    ((U : Mat m) * X * (U : Mat m)ᵀ).det = X.det := by
  rw [det_mul, det_mul, mul_right_comm, ← det_mul, orthogonal_mul_transpose, det_one, one_mul]

/-- Orthogonal conjugation preserves the trace. -/
theorem trace_orthogonal_conj (U : orthogonalGroup (Fin m) ℝ) (X : Mat m) :
    ((U : Mat m) * X * (U : Mat m)ᵀ).trace = X.trace := by
  rw [trace_mul_cycle, transpose_mul_orthogonal, one_mul]

/-- Conjugation by the transposition of `i` and `j` moves the diagonal entry at `j` to `i`. -/
theorem permMatrix_swap_conj_apply (i j : Fin m) (M : Mat m) :
    (Equiv.Perm.permMatrix ℝ (Equiv.swap i j) * M * Equiv.Perm.permMatrix ℝ (Equiv.swap i j)) i i =
      M j j := by
  set σ := Equiv.swap i j
  have hsub : Equiv.Perm.permMatrix ℝ σ * M * Equiv.Perm.permMatrix ℝ σ = M.submatrix σ σ := by
    calc Equiv.Perm.permMatrix ℝ σ * M * Equiv.Perm.permMatrix ℝ σ
        = M.submatrix σ id * σ.toPEquiv.toMatrix := by
          rw [PEquiv.toMatrix_toPEquiv_mul]
      _ = M.submatrix σ σ.symm := by
          rw [PEquiv.mul_toMatrix_toPEquiv, submatrix_submatrix, Function.comp_id,
            Function.id_comp]
      _ = M.submatrix σ σ := by rw [Equiv.symm_swap]
  rw [hsub, submatrix_apply, Equiv.swap_apply_left]

/-- All diagonal entries of `U X Uᵀ` have the same Haar average. -/
theorem integral_orthogonal_conj_apply_self (X : Mat m) (i j : Fin m) :
    ∫ U, (((U : Mat m) * X * (U : Mat m)ᵀ) i i : ℂ) ∂orthogonalHaar m =
      ∫ U, (((U : Mat m) * X * (U : Mat m)ᵀ) j j : ℂ) ∂orthogonalHaar m := by
  set P : Mat m := Equiv.Perm.permMatrix ℝ (Equiv.swap i j)
  have hPT : Pᵀ = P := by rw [transpose_permMatrix, Equiv.Perm.inv_def, Equiv.symm_swap]
  have hP : P ∈ orthogonalGroup (Fin m) ℝ := by
    rw [mem_orthogonalGroup_iff, hPT, ← permMatrix_mul, Equiv.swap_mul_self, permMatrix_one]
  rw [← integral_mul_left_eq_self _ (⟨P, hP⟩ : orthogonalGroup (Fin m) ℝ)]
  refine integral_congr_ae (Filter.Eventually.of_forall fun U => ?_)
  have h : P * (U : Mat m) * X * (P * (U : Mat m))ᵀ = P * ((U : Mat m) * X * (U : Mat m)ᵀ) * P := by
    rw [transpose_mul, hPT]
    simp only [mul_assoc]
  simp only [Submonoid.coe_mul, h]
  exact congrArg _ (permMatrix_swap_conj_apply i j _)

/-- Every diagonal entry of `U X Uᵀ` has Haar average `tr X / m`. -/
theorem integral_orthogonal_conj_apply_self_eq (X : Mat m) (i : Fin m) :
    ∫ U, (((U : Mat m) * X * (U : Mat m)ᵀ) i i : ℂ) ∂orthogonalHaar m = (X.trace : ℂ) / m := by
  have hm : (m : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr i.pos.ne'
  have hint (j : Fin m) : Integrable (fun U : orthogonalGroup (Fin m) ℝ =>
      (((U : Mat m) * X * (U : Mat m)ᵀ) j j : ℂ)) (orthogonalHaar m) :=
    (Complex.continuous_ofReal.comp
      (((continuous_subtype_val.matrix_mul continuous_const).matrix_mul
        continuous_subtype_val.matrix_transpose).matrix_elem j j)).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hpt (U : orthogonalGroup (Fin m) ℝ) :
      ∑ j, (((U : Mat m) * X * (U : Mat m)ᵀ) j j : ℂ) = (X.trace : ℂ) := by
    rw [← trace_orthogonal_conj U X, Matrix.trace, Complex.ofReal_sum]
    rfl
  have hsum : ∑ j, ∫ U, (((U : Mat m) * X * (U : Mat m)ᵀ) j j : ℂ) ∂orthogonalHaar m =
      (X.trace : ℂ) := by
    rw [← integral_finsetSum _ fun j _ => hint j]
    simp_rw [hpt]
    simp
  rw [eq_div_iff hm, ← hsum,
    Finset.sum_congr rfl fun j _ => integral_orthogonal_conj_apply_self X j i]
  simp [mul_comm]

end SFMAT
