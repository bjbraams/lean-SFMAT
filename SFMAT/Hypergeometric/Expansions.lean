module

public import SFMAT.Basic.Series
import SFMAT.Spherical.Factorials
import Mathlib.Basic.Real.Star
import Mathlib.LinearAlgebra.Matrix.ConjTranspose
public import Mathlib.LinearAlgebra.Matrix.Permutation
import Mathlib.MeasureTheory.Function.LocallyIntegrable
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Measure.Haar.Basic
import Mathlib.Topology.Algebra.Support
import Mathlib.Topology.Instances.Matrix

/-!
# Initial terms, binomial expansion and scalar arguments

The one-argument expansion in the C normalization (DLMF §§35.4 and 35.7).
-/

public noncomputable section

namespace SFMAT

open Finset Matrix MeasureTheory

variable {m : ℕ} [NeZero m] {X : Mat m} {B : List ℂ}

omit [NeZero m] in
/-- The formal constant coefficient is one. -/
theorem term_zero (A B : List ℂ) (X : Mat m) : term A B X 0 = 1 := by
  rw [term_def, shapes_zero, sum_singleton, weight_zero, zonal_zero, Nat.factorial_zero]
  simp

/-- Weight one admits only the single box in the first row. -/
theorem shapes_weight_one :
    shapes m 1 = {fun i : Fin m => if i = 0 then 1 else 0} := by
  refine eq_singleton_iff_unique_mem.mpr ⟨?_, ?_⟩
  · rw [shapes_def, mem_filter, Fintype.mem_piFinset]
    refine ⟨fun i => ?_, fun i j hij => ?_, ?_⟩
    · by_cases hi : i = 0 <;> simp only [hi, mem_range] <;> decide
    · by_cases hi : i = 0
      · by_cases hj : j = 0 <;> simp only [hi, hj] <;> decide
      · have hj : j ≠ 0 := fun h => hi (le_antisymm (h ▸ hij) (Fin.zero_le i))
        simp only [hi, hj]
        decide
    · rw [sum_ite_eq_of_mem' univ 0 (fun _ => 1) (mem_univ _)]
  · intro ν hν
    rw [shapes_def, mem_filter, Fintype.mem_piFinset] at hν
    obtain ⟨hbound, hmono, hsum⟩ := hν
    have hle (j : Fin m) : ν j ≤ 1 := Nat.lt_succ_iff.mp (mem_range.mp (hbound j))
    have h0 : ν 0 = 1 := by
      refine le_antisymm (hle 0) ?_
      by_contra h
      have _hzero : ν 0 = 0 := by omega
      have hall (j : Fin m) : ν j = 0 := by
        have := hmono 0 j (Fin.zero_le j)
        omega
      have : ∑ j, ν j = 0 := sum_eq_zero fun j _ => hall j
      omega
    funext i
    by_cases hi : i = 0
    · simp only [hi, h0]
      rfl
    · have hiz : ν i = 0 := by
        by_contra hne
        have hmem : i ∈ univ.erase (0 : Fin m) := mem_erase.mpr ⟨hi, mem_univ _⟩
        have hsplit := sum_erase_add univ ν (mem_univ (0 : Fin m))
        have herase : ∑ j ∈ univ.erase (0 : Fin m), ν j = 0 := by
          rw [h0, hsum] at hsplit
          omega
        exact hne ((sum_eq_zero_iff_of_nonneg (fun _ _ => Nat.zero_le _)).mp herase i hmem)
      simp only [hi, hiz]
      rfl

/-- The shifted factorial of a single first-row box is the parameter itself. -/
theorem shifted_weight_one (θ a : ℂ) :
    shifted θ a (fun i : Fin m => if i = 0 then 1 else 0) = a := by
  rw [shifted_def]
  have hrow (i : Fin m) :
      ∏ j ∈ range ((if i = 0 then 1 else 0)), (a - θ * (i.val : ℂ) + j) =
        if i = 0 then a else 1 := by
    by_cases hi : i = 0
    · rw [hi, Fin.val_zero]
      simp
    · simp [hi]
  simp_rw [hrow]
  rw [prod_ite_eq_of_mem' univ 0 (fun _ => a) (mem_univ _)]

/-- The Jack hook product of one first-row box, at parameter two, equals two. -/
theorem hooks_weight_one :
    hooks 2 (fun i : Fin m => if i = 0 then 1 else 0) = 2 := by
  rw [hooks_def, prod_eq_single_of_mem (0 : Fin m) (mem_univ _)]
  · have hκ : (if (0 : Fin m) = 0 then 1 else 0) = 1 := by simp
    rw [hκ, prod_range_one]
    have hleg : (univ.filter fun t : Fin m =>
        (0 : Fin m) < t ∧ 0 < (if t = 0 then 1 else 0)).card = 0 := by
      rw [card_eq_zero, filter_eq_empty_iff]
      intro t _ ht
      have ht0 : t ≠ 0 := ne_of_gt ht.1
      simp only [ht0, ite_false] at ht
      exact Nat.not_lt_zero _ ht.2
    simp only [hleg, Nat.sub_self, Nat.cast_zero, mul_zero, add_zero, zero_add, mul_one, one_mul]
  · intro i _ hi
    have hi0 : (if i = 0 then 1 else 0) = 0 := by
      simp [hi]
    rw [hi0, prod_range_zero]

/-- The trace normalization of a single first-row box equals the matrix order. -/
theorem zonalMass_weight_one :
    zonalMass (fun i : Fin m => if i = 0 then 1 else 0) = m := by
  rw [zonalMass_def, hooks_weight_one, shifted_weight_one]
  have hsum : ∑ i : Fin m, (if i = 0 then 1 else 0) = 1 := by
    rw [sum_ite_eq_of_mem' univ 0 (fun _ => 1) (mem_univ _)]
  rw [hsum, Nat.factorial_one, pow_one, Nat.cast_one, mul_one]
  ring

/-- The leading principal minor of order one is the upper-left entry. -/
theorem minor_index_zero (Y : Mat m) : minor Y 0 = Y 0 0 := by
  rw [minor_def]
  have hcard : Fintype.card (Fin ((0 : Fin m).val + 1)) = 1 := by
    rw [Fin.val_zero, Nat.zero_add, Fintype.card_fin]
  rw [det_eq_elem_of_card_eq_one hcard 0, submatrix_apply]
  have hcast : Fin.castLE (0 : Fin m).isLt (0 : Fin ((0 : Fin m).val + 1)) = 0 := by
    apply Fin.ext
    rw [Fin.val_castLE, Fin.val_zero, Fin.val_zero]
  rw [hcast]

/-- The principal power of a single first-row box is the upper-left entry. -/
theorem principalPower_weight_one (Y : Mat m) :
    principalPower (fun i : Fin m => if i = 0 then 1 else 0) Y = Y 0 0 := by
  rw [principalPower_def]
  have hpow (i : Fin m) :
      minor Y i ^ ((if i = 0 then 1 else 0) -
          if h : i.val + 1 < m then (if (⟨i.val + 1, h⟩ : Fin m) = 0 then 1 else 0) else 0) =
        if i = 0 then Y 0 0 else 1 := by
    by_cases hi : i = 0
    · subst hi
      simp [minor_index_zero, pow_one]
    · simp [hi, pow_zero]
  simp_rw [hpow]
  rw [prod_ite_eq_of_mem' univ 0 (fun _ => Y 0 0) (mem_univ _)]

omit [NeZero m] in
/-- An orthogonal conjugate has the same trace as the original symmetric matrix. -/
theorem trace_orthogonal_conj (hx : X.IsHermitian) (U : orthogonalGroup (Fin m) ℝ) :
    trace ((U : Mat m) * X * (U : Mat m)ᵀ) = X.trace := by
  have hmem : (U : Mat m) ∈ unitary (Mat m) := by
    simpa only [orthogonalGroup, unitaryGroup] using U.property
  have hUU : (U : Mat m)ᵀ * (U : Mat m) = 1 := by
    have hstar := (Unitary.mem_iff.mp hmem).1
    simpa [star_eq_conjTranspose, conjTranspose_eq_transpose_of_trivial] using hstar
  have hX : Xᵀ = X := by
    rw [← conjTranspose_eq_transpose_of_trivial]
    exact hx
  calc
    trace ((U : Mat m) * X * (U : Mat m)ᵀ)
        = trace ((U : Mat m) * Xᵀ * (U : Mat m)ᵀ) := by rw [hX]
    _ = trace ((U : Mat m)ᵀ * (U : Mat m) * Xᵀ) := trace_mul_cycle _ _ _
    _ = trace (1 * Xᵀ) := by rw [hUU]
    _ = trace Xᵀ := by rw [one_mul]
    _ = X.trace := by rw [hX]

/-- Conjugation by the transposition of indices `0` and `i` moves the upper-left entry. -/
theorem conj_swap_entry (i : Fin m) (M : Mat m) :
    (Equiv.Perm.permMatrix ℝ (Equiv.swap (0 : Fin m) i) * M *
        Equiv.Perm.permMatrix ℝ (Equiv.swap (0 : Fin m) i)) 0 0 = M i i := by
  let σ : Equiv.Perm (Fin m) := Equiv.swap 0 i
  let P : Mat m := Equiv.Perm.permMatrix ℝ σ
  have hsub : P * M * P = M.submatrix σ σ := by
    calc
      P * M * P = (M.submatrix σ id) * σ.toPEquiv.toMatrix := by
        rw [PEquiv.toMatrix_toPEquiv_mul]
      _ = (M.submatrix σ id).submatrix id σ.symm := by rw [PEquiv.mul_toMatrix_toPEquiv]
      _ = M.submatrix σ σ.symm := by rw [submatrix_submatrix, Function.comp_id, Function.id_comp]
      _ = M.submatrix σ σ := by rw [Equiv.symm_swap]
  rw [hsub, submatrix_apply, Equiv.swap_apply_left]

/-- Left multiplication by a transposition equates two diagonal Haar integrals. -/
theorem integral_diag_swap (j : Fin m) :
    ∫ U : orthogonalGroup (Fin m) ℝ,
        (((U : Mat m) * X * (U : Mat m)ᵀ) 0 0 : ℂ) ∂orthogonalHaar m =
      ∫ U : orthogonalGroup (Fin m) ℝ,
        (((U : Mat m) * X * (U : Mat m)ᵀ) j j : ℂ) ∂orthogonalHaar m := by
  have : CompactSpace (orthogonalGroup (Fin m) ℝ) := compactSpace_orthogonalGroup m
  have : Measure.IsMulLeftInvariant (orthogonalHaar m) := by
    rw [orthogonalHaar_def]
    infer_instance
  let σ : Equiv.Perm (Fin m) := Equiv.swap 0 j
  let P : Mat m := Equiv.Perm.permMatrix ℝ σ
  have hPT : Pᵀ = P := by
    rw [transpose_permMatrix, Equiv.Perm.inv_def, Equiv.symm_swap]
  have hPP : P * P = 1 := by
    rw [← permMatrix_mul, Equiv.swap_mul_self, permMatrix_one]
  have hstar : star P = P := by
    rw [star_eq_conjTranspose, conjTranspose_eq_transpose_of_trivial, hPT]
  have hmem : P ∈ orthogonalGroup (Fin m) ℝ := by
    rw [orthogonalGroup, unitaryGroup, Unitary.mem_iff, hstar]
    exact ⟨hPP, hPP⟩
  let p : orthogonalGroup (Fin m) ℝ := ⟨P, hmem⟩
  have hfun := integral_mul_left_eq_self (μ := orthogonalHaar m)
    (fun U : orthogonalGroup (Fin m) ℝ =>
      (((U : Mat m) * X * (U : Mat m)ᵀ) 0 0 : ℂ)) p
  rw [← hfun]
  refine integral_congr_ae ?_
  filter_upwards with U
  have hcoe : ((p * U : orthogonalGroup (Fin m) ℝ) : Mat m) = P * (U : Mat m) := by
    simp [p]
  have hassoc : (P * (U : Mat m)) * X * ((U : Mat m)ᵀ * P) =
      P * ((U : Mat m) * X * (U : Mat m)ᵀ) * P := by
    simp only [mul_assoc]
  rw [hcoe, transpose_mul, hPT, hassoc, conj_swap_entry j ((U : Mat m) * X * (U : Mat m)ᵀ)]

/-- Every diagonal entry of `U X Uᵀ` has Haar integral `trace X / m`. -/
theorem integral_orthogonal_diag (hx : X.IsHermitian) (i : Fin m) :
    ∫ U : orthogonalGroup (Fin m) ℝ,
        (((U : Mat m) * X * (U : Mat m)ᵀ) i i : ℂ) ∂orthogonalHaar m =
      (X.trace : ℂ) / m := by
  have : CompactSpace (orthogonalGroup (Fin m) ℝ) := compactSpace_orthogonalGroup m
  have : IsFiniteMeasureOnCompacts (orthogonalHaar m) := by
    rw [orthogonalHaar_def]
    infer_instance
  have : IsFiniteMeasure (orthogonalHaar m) := inferInstance
  have hcont (j : Fin m) : Continuous fun U : orthogonalGroup (Fin m) ℝ =>
      (((U : Mat m) * X * (U : Mat m)ᵀ) j j : ℂ) :=
    Complex.continuous_ofReal.comp <|
      ((continuous_subtype_val.matrix_mul continuous_const).matrix_mul
        continuous_subtype_val.matrix_transpose).matrix_elem j j
  have hint (j : Fin m) : Integrable (fun U : orthogonalGroup (Fin m) ℝ =>
      (((U : Mat m) * X * (U : Mat m)ᵀ) j j : ℂ)) (orthogonalHaar m) :=
    (hcont j).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hsum :
      ∑ j, ∫ U, (((U : Mat m) * X * (U : Mat m)ᵀ) j j : ℂ) ∂orthogonalHaar m =
        (X.trace : ℂ) := by
    rw [← integral_finsetSum _ fun j _ => hint j]
    have hpt (U : orthogonalGroup (Fin m) ℝ) :
        ∑ j, (((U : Mat m) * X * (U : Mat m)ᵀ) j j : ℂ) = (X.trace : ℂ) := by
      rw [← trace_orthogonal_conj hx U, Matrix.trace]
      simp_rw [← Matrix.diag_apply]
      rw [← Complex.ofReal_sum]
    simp_rw [hpt]
    exact integral_orthogonalHaar_const _ _
  have hm : (m : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne m)
  have hfac : (m : ℂ) *
      ∫ U, (((U : Mat m) * X * (U : Mat m)ᵀ) i i : ℂ) ∂orthogonalHaar m = (X.trace : ℂ) := by
    rw [← hsum]
    rw [Finset.sum_congr rfl fun j _ => (integral_diag_swap j).symm.trans (integral_diag_swap i)]
    simp [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
  rw [eq_div_iff_mul_eq hm, mul_comm]
  exact hfac

/-- Linear coefficient for admissible denominator parameters. -/
theorem pfq_linear (A : List ℂ) (hb : Regular m (1 / 2) B) (hx : X.IsHermitian) :
    term A B X 1 = A.prod / B.prod * X.trace := by
  let κ : Fin m → ℕ := fun i => if i = 0 then 1 else 0
  -- Admissibility keeps every lower factorial off zero (DLMF §35.7).
  have _hden : B.prod ≠ 0 := by
    intro h0
    have hmem : (0 : ℂ) ∈ B := List.prod_eq_zero_iff.mp h0
    have hs := hb.shifted_ne_zero hmem κ
    rw [shifted_weight_one] at hs
    exact hs rfl
  have hsph : spherical κ X = (X.trace : ℂ) / m := by
    rw [spherical_def]
    unfold κ
    simp_rw [principalPower_weight_one]
    exact integral_orthogonal_diag hx 0
  have hm : (m : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne m)
  have hshift (L : List ℂ) : (L.map fun a => shifted (1 / 2) a κ) = L := by
    induction L with
    | nil => rfl
    | cons a L ih =>
      rw [List.map_cons, ih]
      congr 1
      unfold κ
      exact shifted_weight_one (1 / 2) a
  rw [term_def, shapes_weight_one, sum_singleton, weight_def, zonal_def, zonalMass_weight_one,
    hsph, hshift A, hshift B, Nat.factorial_one, Nat.cast_one, div_one, mul_div_cancel₀ _ hm]

/-- The binomial series sums to a determinant power for a symmetric contraction. -/
theorem hasSum_binomial (a : ℂ) (hl : (1 + X).PosDef) (hu : (1 - X).PosDef) :
    HasSum (term [a] [] X) (detPow (1 - X) (-a)) := by
  sorry

/-- At a scalar matrix the exponent in the scalar binomial formula is multiplied by rank. -/
theorem pfq_scalar_binomial (m : ℕ) [NeZero m] (a : ℂ) (t : ℝ) (ht : |t| < 1) :
    HasSum (term [a] [] (t • (1 : Mat m))) ((1 - (t : ℂ)) ^ (-(m : ℂ) * a)) := by
  sorry

end SFMAT
