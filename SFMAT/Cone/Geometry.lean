module

public import SFMAT.Basic.Powers

import TauCeti.Analysis.Matrix.LDL
import TauCeti.LinearAlgebra.Matrix.Triangular

/-!
# Duality, congruence and principal powers

The real symmetric cone with the trace pairing and the lower triangular action
(Faraut and Korányi, Analysis on Symmetric Cones, Chapters III and VI).
-/

public noncomputable section

namespace SFMAT

open Matrix

open scoped MatrixOrder

variable {m : ℕ} [NeZero m] {X Y : Mat m}

omit [NeZero m] in
/-- The closed real cone is self-dual for the trace inner product. -/
theorem posSemidef_iff_trace_nonneg (hx : X.IsHermitian) :
    X.PosSemidef ↔ ∀ Y : Mat m, Y.PosSemidef → 0 ≤ (X * Y).trace := by
  constructor
  · intro hX Y hY
    have hsqrt : star (CFC.sqrt X) = CFC.sqrt X := (CFC.sqrt_nonneg X).star_eq
    have hcong : (CFC.sqrt X * Y * CFC.sqrt X).PosSemidef := by
      have hmid : (CFC.sqrt X * Y * star (CFC.sqrt X)).PosSemidef := by
        rw [star_eq_conjTranspose]
        exact hY.mul_mul_conjTranspose_same (CFC.sqrt X)
      rwa [hsqrt] at hmid
    have htr : (CFC.sqrt X * Y * CFC.sqrt X).trace = (X * Y).trace := by
      rw [trace_mul_cycle, CFC.sqrt_mul_sqrt_self X hX.nonneg]
    rw [← htr]
    exact hcong.trace_nonneg
  · intro h
    rw [hx.posSemidef_iff_eigenvalues_nonneg, Pi.le_def]
    intro i
    let v : Fin m → ℝ := WithLp.ofLp (hx.eigenvectorBasis i)
    have hY : (vecMulVec v (star v)).PosSemidef := posSemidef_vecMulVec_self_star v
    have hquad : hx.eigenvalues i = v ⬝ᵥ (X *ᵥ v) := by
      simpa [v, star_trivial, RCLike.re_to_real] using hx.eigenvalues_eq i
    have htr : (X * vecMulVec v (star v)).trace = hx.eigenvalues i := by
      rw [mul_vecMulVec, trace_vecMulVec, dotProduct_comm, star_trivial, ← hquad]
    exact htr ▸ h _ hY

omit [NeZero m] in
/-- Two invertible matrices represent the same positive form precisely when
they differ by an orthogonal right factor. -/
theorem congr_orbit_eq_iff (g h : (Mat m)ˣ) :
    (g : Mat m) * (g : Mat m)ᵀ = (h : Mat m) * (h : Mat m)ᵀ ↔
      ∃ U : orthogonalGroup (Fin m) ℝ, (g : Mat m) = (h : Mat m) * (U : Mat m) := by
  constructor
  · intro hgh
    let hi : Mat m := ↑(h⁻¹)
    let hm : Mat m := h
    let gm : Mat m := g
    have hL : hi * hm = 1 := h.inv_mul
    have hR : hm * hi = 1 := h.mul_inv
    have hRT : hmᵀ * hiᵀ = 1 := by
      simpa [transpose_mul, transpose_one] using congr_arg (·ᵀ) hL
    let A : Mat m := hi * gm
    have hA : A * Aᵀ = 1 := by
      dsimp only [A]
      rw [transpose_mul, mul_assoc hi gm (gmᵀ * hiᵀ), ← mul_assoc gm gmᵀ hiᵀ, hgh]
      rw [← mul_assoc hi (hm * hmᵀ) hiᵀ, ← mul_assoc hi hm hmᵀ]
      rw [mul_assoc (hi * hm) hmᵀ hiᵀ, hL, hRT, one_mul]
    refine ⟨⟨A, (mem_orthogonalGroup_iff (Fin m) ℝ).mpr hA⟩, ?_⟩
    dsimp only [A]
    rw [← mul_assoc, hR, one_mul]
  · rintro ⟨U, hU⟩
    have horth : (U : Mat m) * (U : Mat m)ᵀ = 1 :=
      (mem_orthogonalGroup_iff (Fin m) ℝ).mp U.property
    rw [hU, transpose_mul,
      mul_assoc (h : Mat m) (U : Mat m) ((U : Mat m)ᵀ * (h : Mat m)ᵀ),
      ← mul_assoc (U : Mat m) ((U : Mat m)ᵀ) ((h : Mat m)ᵀ), horth, one_mul]

omit [NeZero m] in
/-- The determinant of the real Jordan quadratic action factors into three determinants. -/
theorem det_quadraticRep (X Y : Mat m) : (X * Y * X).det = X.det ^ 2 * Y.det := by
  rw [det_mul, det_mul, sq, mul_right_comm]

omit [NeZero m] in
/-- Every positive definite matrix has a unique positive-diagonal lower factor. -/
theorem existsUnique_lower (hx : X.PosDef) :
    ∃! T : Mat m, (∀ i j, i < j → T i j = 0) ∧ (∀ i, 0 < T i i) ∧ X = T * Tᵀ := by
  obtain ⟨B, hB, hBpos, hBX⟩ := hx.exists_isUpperTriangular_conjTranspose_mul_self_eq
  have hBlow : Bᵀ.IsLowerTriangular := by
    intro i j hij
    have hij' : i < j := OrderDual.toDual_lt_toDual.mp hij
    simpa [transpose_apply] using hB (i := j) (j := i) hij'
  have hBpos' : ∀ i, 0 < (Bᵀ) i i := fun i ↦ by
    simpa [transpose_apply] using hBpos i
  have hX : X = Bᵀ * (Bᵀ)ᵀ := by
    rw [transpose_transpose, ← conjTranspose_eq_transpose_of_trivial B, hBX]
  refine ExistsUnique.intro (Bᵀ) ⟨fun i j hij ↦ ?_, hBpos', hX⟩ ?_
  · simpa [transpose_apply] using hB (i := j) (j := i) hij
  · intro T ⟨hTzero, hTpos, hTX⟩
    have hTtri : T.IsLowerTriangular := fun i j hij ↦
      hTzero i j (OrderDual.toDual_lt_toDual.mp hij)
    exact hTtri.eq_of_mul_transpose_self_eq hBlow hTpos hBpos' (by rw [← hTX, hX])

/-- Lower triangular congruence acts on generalized powers by a character. -/
theorem vectorPower_lower_congr (s : Fin m → ℂ) (T : Mat m)
    (ht : ∀ i j, i < j → T i j = 0) (hd : ∀ i, 0 < T i i) (hy : Y.PosDef) :
    vectorPower s (T * Y * Tᵀ) = vectorPower s (T * Tᵀ) * vectorPower s Y := by
  sorry

end SFMAT
