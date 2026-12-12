module

public import SFMAT.Basic.Powers

import TauCeti.Analysis.Matrix.LDL
import TauCeti.LinearAlgebra.Matrix.Triangular

/-!
# Duality, congruence and triangular factorization

The real symmetric cone with the trace pairing, its congruence orbits, and the action of the
lower triangular group.

## Main results

* `SFMAT.posSemidef_iff_trace_nonneg`: the closed cone is self-dual for the trace pairing.
* `SFMAT.mul_transpose_eq_mul_transpose_iff`: `g gᵀ = h hᵀ` exactly when `g = h U` with `U`
  orthogonal, so the cone is the orbit space of the general linear group modulo the orthogonal
  group.
* `SFMAT.det_mul_mul_self`: the determinant of the quadratic action `Y ↦ XYX`.
* `SFMAT.existsUnique_lowerTriangular`: the Cholesky factorization of a positive definite
  matrix, with positive diagonal, is unique.
* `SFMAT.vectorPower_lower_congr`: the generalized power is a character of the lower
  triangular group.

The first four results hold for an arbitrary finite index type.

## References

* Faraut and Korányi, *Analysis on Symmetric Cones*, Chapters III and VI.
-/

public noncomputable section

namespace SFMAT

open Matrix

open scoped MatrixOrder

section General

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- The closed cone of positive semidefinite real matrices is self-dual for the trace
pairing. -/
theorem posSemidef_iff_trace_nonneg {X : Matrix n n ℝ} (hx : X.IsHermitian) :
    X.PosSemidef ↔ ∀ Y : Matrix n n ℝ, Y.PosSemidef → 0 ≤ (X * Y).trace := by
  constructor
  · intro hX Y hY
    have hcong : (CFC.sqrt X * Y * CFC.sqrt X).PosSemidef := by
      have h := hY.mul_mul_conjTranspose_same (CFC.sqrt X)
      rwa [← star_eq_conjTranspose, (CFC.sqrt_nonneg X).star_eq] at h
    rw [← CFC.sqrt_mul_sqrt_self X hX.nonneg, ← trace_mul_cycle]
    exact hcong.trace_nonneg
  · intro h
    rw [hx.posSemidef_iff_eigenvalues_nonneg, Pi.le_def]
    intro i
    let v : n → ℝ := WithLp.ofLp (hx.eigenvectorBasis i)
    have hquad : hx.eigenvalues i = v ⬝ᵥ (X *ᵥ v) := by
      simpa [v, star_trivial, RCLike.re_to_real] using hx.eigenvalues_eq i
    have htr : (X * vecMulVec v (star v)).trace = hx.eigenvalues i := by
      rw [mul_vecMulVec, trace_vecMulVec, dotProduct_comm, star_trivial, ← hquad]
    exact htr ▸ h _ (posSemidef_vecMulVec_self_star v)

/-- Two invertible matrices give the same positive form `g gᵀ = h hᵀ` exactly when they differ by
an orthogonal right factor. -/
theorem mul_transpose_eq_mul_transpose_iff (g h : (Matrix n n ℝ)ˣ) :
    (g : Matrix n n ℝ) * (g : Matrix n n ℝ)ᵀ = (h : Matrix n n ℝ) * (h : Matrix n n ℝ)ᵀ ↔
      ∃ U : orthogonalGroup n ℝ, (g : Matrix n n ℝ) = (h : Matrix n n ℝ) * (U : Matrix n n ℝ) := by
  constructor
  · intro hgh
    let hi : Matrix n n ℝ := ↑(h⁻¹)
    let hm : Matrix n n ℝ := h
    let gm : Matrix n n ℝ := g
    have hL : hi * hm = 1 := h.inv_mul
    have hR : hm * hi = 1 := h.mul_inv
    have hRT : hmᵀ * hiᵀ = 1 := by
      simpa [transpose_mul, transpose_one] using congr_arg (·ᵀ) hL
    let A : Matrix n n ℝ := hi * gm
    have hA : A * Aᵀ = 1 := by
      dsimp only [A]
      rw [transpose_mul, mul_assoc hi gm (gmᵀ * hiᵀ), ← mul_assoc gm gmᵀ hiᵀ, hgh,
        ← mul_assoc hi (hm * hmᵀ) hiᵀ, ← mul_assoc hi hm hmᵀ, mul_assoc (hi * hm) hmᵀ hiᵀ, hL,
        hRT, one_mul]
    refine ⟨⟨A, (mem_orthogonalGroup_iff n ℝ).mpr hA⟩, ?_⟩
    dsimp only [A]
    rw [← mul_assoc, hR, one_mul]
  · rintro ⟨U, hU⟩
    rw [hU, transpose_mul, mul_assoc, ← mul_assoc (U : Matrix n n ℝ),
      (mem_orthogonalGroup_iff n ℝ).mp U.2, one_mul]

/-- The determinant of the quadratic action `Y ↦ XYX` multiplies by `(det X) ^ 2`, over any
commutative ring. -/
theorem det_mul_mul_self {R : Type*} [CommRing R] (X Y : Matrix n n R) :
    (X * Y * X).det = X.det ^ 2 * Y.det := by
  rw [det_mul, det_mul, sq, mul_right_comm]

omit [DecidableEq n] in
/-- A positive definite matrix has a unique lower triangular factor `T` with positive diagonal
such that `X = T Tᵀ`. -/
theorem existsUnique_lowerTriangular [LinearOrder n] [LocallyFiniteOrderBot n] {X : Matrix n n ℝ}
    (hx : X.PosDef) :
    ∃! T : Matrix n n ℝ, T.IsLowerTriangular ∧ (∀ i, 0 < T i i) ∧ X = T * Tᵀ := by
  obtain ⟨B, hB, hBpos, hBX⟩ := hx.exists_isUpperTriangular_conjTranspose_mul_self_eq
  have hBlow : Bᵀ.IsLowerTriangular := fun i j hij => by
    simpa [transpose_apply] using hB (i := j) (j := i) hij
  have hBpos' (i : n) : 0 < Bᵀ i i := by simpa [transpose_apply] using hBpos i
  have hX : X = Bᵀ * (Bᵀ)ᵀ := by
    rw [transpose_transpose, ← conjTranspose_eq_transpose_of_trivial B, hBX]
  refine ⟨Bᵀ, ⟨hBlow, hBpos', hX⟩, fun T ⟨hT, hTpos, hTX⟩ => ?_⟩
  exact hT.eq_of_mul_transpose_self_eq hBlow hTpos hBpos' (by rw [← hTX, hX])

end General

variable {m : ℕ} {Y : Mat m}

/-- Congruence by a lower triangular matrix with positive diagonal multiplies generalized powers
of a positive definite matrix by the power of the congruence factor: the generalized power is a
character of the lower triangular group (Faraut and Korányi, Chapter VI). -/
theorem vectorPower_lower_congr (s : Fin m → ℂ) {T : Mat m} (ht : T.IsLowerTriangular)
    (hd : ∀ i, 0 < T i i) (hy : Y.PosDef) :
    vectorPower s (T * Y * Tᵀ) = vectorPower s (T * Tᵀ) * vectorPower s Y := by
  sorry

end SFMAT
