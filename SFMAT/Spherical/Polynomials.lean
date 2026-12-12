module

public import SFMAT.Basic.Zonal

/-!
# Spherical polynomials and the trace normalization

The polynomial of a rectangular diagram and the trace sum fix the two
normalizations of DLMF §35.4.
-/

public noncomputable section

namespace SFMAT

variable {m : ℕ} [NeZero m]

/-- A rectangular partition gives an integral power of the determinant. -/
theorem spherical_rectangle (N : ℕ) (X : Mat m) :
    spherical (fun _ => N) X = (X.det : ℂ) ^ N := by
  rw [spherical_def]
  have horth : ∀ U : Matrix.orthogonalGroup (Fin m) ℝ,
      (U : Mat m) * (U : Mat m).transpose = 1 := by
    intro U
    have hmem : (U : Mat m) ∈ unitary (Mat m) := by
      simpa only [Matrix.orthogonalGroup, Matrix.unitaryGroup] using U.property
    have hU : (U : Mat m) * star (U : Mat m) = 1 := (Unitary.mem_iff.mp hmem).2
    simpa [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial] using hU
  have hdetU : ∀ U : Matrix.orthogonalGroup (Fin m) ℝ,
      ((U : Mat m) * X * (U : Mat m).transpose).det = X.det := by
    intro U
    have hsq : (U : Mat m).det ^ 2 = 1 := by
      have h1 : ((U : Mat m) * (U : Mat m).transpose).det = 1 := by
        rw [horth U, Matrix.det_one]
      rwa [Matrix.det_mul, Matrix.det_transpose, ← pow_two] at h1
    rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose, mul_right_comm, ← pow_two, hsq,
      one_mul]
  have hpow : ∀ Y : Mat m, principalPower (fun _ => N) Y = Y.det ^ N := by
    intro Y
    rw [principalPower_def]
    have hm : m - 1 + 1 = m :=
      Nat.sub_add_cancel (Nat.one_le_iff_ne_zero.mpr (NeZero.ne m))
    let i₀ : Fin m := ⟨m - 1, Nat.sub_lt (Nat.pos_of_neZero m) Nat.one_pos⟩
    let e : Fin (i₀.val + 1) ≃ Fin m :=
      { toFun := Fin.castLE i₀.isLt
        invFun := fun j => ⟨j.val, hm.symm ▸ j.isLt⟩
        left_inv := fun _ => Fin.ext rfl
        right_inv := fun _ => Fin.ext rfl }
    have hnot : ¬ i₀.val + 1 < m := by
      rw [hm]
      exact lt_irrefl m
    rw [Finset.prod_eq_single_of_mem i₀ (Finset.mem_univ _) fun i _ hi => by
      have hlt : i.val + 1 < m := by
        have hne : i.val ≠ m - 1 := fun h => hi (Fin.ext h)
        have hbound : i.val < m := i.isLt
        omega
      rw [dite_eq_left hlt, Nat.sub_self, pow_zero]]
    rw [dite_eq_right hnot, Nat.sub_zero, minor_def]
    have hsame : Y.submatrix (Fin.castLE i₀.isLt) (Fin.castLE i₀.isLt) =
        Y.submatrix (⇑e) (⇑e) := by
      ext a b
      rw [Matrix.submatrix_apply, Matrix.submatrix_apply]
      exact congrArg₂ Y (Fin.ext rfl) (Fin.ext rfl)
    rw [hsame, Matrix.det_submatrix_equiv_self e]
  simp_rw [hpow, hdetU, Complex.ofReal_pow, integral_orthogonalHaar_const]

/-- The trace power is the sum of the zonal polynomials of that weight. -/
theorem sum_zonal (k : ℕ) (X : Mat m) (hx : X.IsHermitian) :
    ∑ κ ∈ shapes m k, zonal κ X = (X.trace : ℂ) ^ k := by
  sorry

end SFMAT
