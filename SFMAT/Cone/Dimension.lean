module

public import Mathlib.Algebra.Quaternion
public import Mathlib.Basic.Real.Star
public import Mathlib.LinearAlgebra.Matrix.ConjTranspose

import Mathlib.Algebra.Module.Equiv.Basic
import Mathlib.Algebra.Ring.Parity
import Mathlib.Data.Fintype.Prod
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.RingTheory.Finiteness.Prod

/-!
# Dimension of the quaternionic Hermitian space

A quaternionic Hermitian matrix has real diagonal entries and an arbitrary
quaternion above the diagonal, with the lower entry equal to its conjugate.
These real parameters number `m * (2 * m - 1)`, including the zero space at
`m = 0`.

## Main definitions

* `SFMAT.QuaternionHermitian m`: quaternionic Hermitian `m × m` matrices as a real vector space.
* `SFMAT.quaternionHermitianOfParamₗ m`: the linear map from real coordinates to matrices.

## Main results

* `SFMAT.finrank_quaternionHermitian`: the real dimension is `m (2m - 1)`.

## References

* Faraut and Korányi, *Analysis on Symmetric Cones*, Chapter V.
-/

public noncomputable section

namespace SFMAT

/-- Quaternion conjugation commutes with real scalar multiplication. -/
scoped instance starModuleQuaternion : StarModule ℝ (Quaternion ℝ) where
  star_smul r q := by rw [Quaternion.star_smul, star_trivial r]

/-- Strictly upper-triangular positions of an `m × m` matrix. -/
abbrev QuaternionStrictUpper (m : ℕ) := {p : Fin m × Fin m // p.1 < p.2}

/-- Real coordinates of a quaternionic Hermitian matrix: one real for each
diagonal entry, and the four real components of each strict upper-triangular
quaternion. -/
abbrev QuaternionHermitianParam (m : ℕ) :=
  (Fin m → ℝ) × (QuaternionStrictUpper m → Fin 4 → ℝ)

/-- Quaternionic Hermitian matrices of size `m`, as a real vector space. -/
abbrev QuaternionHermitian (m : ℕ) :=
  selfAdjoint.submodule ℝ (Matrix (Fin m) (Fin m) (Quaternion ℝ))

/-- The four real coordinates of a quaternion, in the order `re`, `i`, `j`, `k`. -/
abbrev quaternionToTuple : Quaternion ℝ ≃ₗ[ℝ] Fin 4 → ℝ :=
  QuaternionAlgebra.linearEquivTuple (-1) 0 (-1)

variable (m : ℕ)

/-- The real diagonal and the strict upper triangle determine a quaternionic
matrix whose strict lower triangle is the conjugate of the upper triangle.
On the diagonal the two strict inequalities fail, so the entry is the given
real; at `m = 0` the matrix is empty. -/
def quaternionHermitianMatrix (p : QuaternionHermitianParam m) :
    Matrix (Fin m) (Fin m) (Quaternion ℝ) :=
  fun i j =>
    if hij : i < j then quaternionToTuple.symm (p.2 ⟨(i, j), hij⟩)
    else if hji : j < i then star (quaternionToTuple.symm (p.2 ⟨(j, i), hji⟩))
    else p.1 i

/-- A strict upper-triangular entry is the quaternion with the given coordinates. -/
lemma quaternionHermitianMatrix_apply_lt (p : QuaternionHermitianParam m) {i j : Fin m}
    (hij : i < j) :
    quaternionHermitianMatrix m p i j = quaternionToTuple.symm (p.2 ⟨(i, j), hij⟩) := by
  rw [quaternionHermitianMatrix, dite_eq_left hij]

/-- A strict lower-triangular entry is the conjugate of the opposite upper entry. -/
lemma quaternionHermitianMatrix_apply_gt (p : QuaternionHermitianParam m) {i j : Fin m}
    (hij : i < j) :
    quaternionHermitianMatrix m p j i =
      star (quaternionToTuple.symm (p.2 ⟨(i, j), hij⟩)) := by
  rw [quaternionHermitianMatrix, dite_eq_right (lt_asymm hij), dite_eq_left hij]

/-- A diagonal entry is the real scalar placed there. -/
lemma quaternionHermitianMatrix_apply_eq (p : QuaternionHermitianParam m) (i : Fin m) :
    quaternionHermitianMatrix m p i i = p.1 i := by
  rw [quaternionHermitianMatrix, dite_eq_right (lt_irrefl i), dite_eq_right (lt_irrefl i)]

/-- The matrix built from diagonal and upper-triangular coordinates is Hermitian. -/
lemma quaternionHermitianMatrix_isSelfAdjoint (p : QuaternionHermitianParam m) :
    IsSelfAdjoint (quaternionHermitianMatrix m p) := by
  rw [isSelfAdjoint_iff]
  refine Matrix.ext fun i j => ?_
  rw [Matrix.star_apply]
  rcases lt_trichotomy i j with hij | rfl | hij
  · rw [quaternionHermitianMatrix_apply_gt m p hij, quaternionHermitianMatrix_apply_lt m p hij,
      star_star]
  · rw [quaternionHermitianMatrix_apply_eq m p i, Quaternion.star_coe]
  · rw [quaternionHermitianMatrix_apply_lt m p hij, quaternionHermitianMatrix_apply_gt m p hij]

/-- Conjugate symmetry of the entries of a quaternionic Hermitian matrix. -/
lemma star_apply_quaternionHermitian (A : QuaternionHermitian m) (i j : Fin m) :
    star (A.1 j i) = A.1 i j := by
  simpa [Matrix.star_apply] using congr_fun (congr_fun A.2.star_eq i) j

/-- Adding diagonal and upper-triangular coordinates adds the matrices they determine. -/
lemma quaternionHermitianMatrix_add (p q : QuaternionHermitianParam m) :
    quaternionHermitianMatrix m (p + q) =
      quaternionHermitianMatrix m p + quaternionHermitianMatrix m q := by
  refine Matrix.ext fun i j => ?_
  rcases lt_trichotomy i j with hij | rfl | hij
  · rw [Matrix.add_apply, quaternionHermitianMatrix_apply_lt m (p + q) hij,
      quaternionHermitianMatrix_apply_lt m p hij, quaternionHermitianMatrix_apply_lt m q hij,
      Prod.snd_add, Pi.add_apply, LinearEquiv.map_add]
  · rw [Matrix.add_apply, quaternionHermitianMatrix_apply_eq m (p + q) i,
      quaternionHermitianMatrix_apply_eq m p i, quaternionHermitianMatrix_apply_eq m q i,
      Prod.fst_add, Pi.add_apply, Quaternion.coe_add]
  · rw [Matrix.add_apply, quaternionHermitianMatrix_apply_gt m (p + q) hij,
      quaternionHermitianMatrix_apply_gt m p hij, quaternionHermitianMatrix_apply_gt m q hij,
      Prod.snd_add, Pi.add_apply, LinearEquiv.map_add, star_add]

/-- Scaling diagonal and upper-triangular coordinates scales the matrix they determine. -/
lemma quaternionHermitianMatrix_smul (r : ℝ) (p : QuaternionHermitianParam m) :
    quaternionHermitianMatrix m (r • p) = r • quaternionHermitianMatrix m p := by
  refine Matrix.ext fun i j => ?_
  rcases lt_trichotomy i j with hij | rfl | hij
  · rw [Matrix.smul_apply, quaternionHermitianMatrix_apply_lt m (r • p) hij,
      quaternionHermitianMatrix_apply_lt m p hij, Prod.smul_snd, Pi.smul_apply,
      LinearEquiv.map_smul]
  · rw [Matrix.smul_apply, quaternionHermitianMatrix_apply_eq m (r • p) i,
      quaternionHermitianMatrix_apply_eq m p i, Prod.smul_fst, Pi.smul_apply, Quaternion.coe_smul]
  · rw [Matrix.smul_apply, quaternionHermitianMatrix_apply_gt m (r • p) hij,
      quaternionHermitianMatrix_apply_gt m p hij, Prod.smul_snd, Pi.smul_apply,
      LinearEquiv.map_smul, Quaternion.star_smul]

/-- The coordinate construction lands in the Hermitian subspace. -/
lemma quaternionHermitianMatrix_mem (p : QuaternionHermitianParam m) :
    quaternionHermitianMatrix m p ∈ QuaternionHermitian m := by
  rw [← Submodule.mem_toAddSubgroup, selfAdjoint.toAddSubgroup_submodule, selfAdjoint.mem_iff,
    ← isSelfAdjoint_iff]
  exact quaternionHermitianMatrix_isSelfAdjoint m p

/-- Coordinates determine a quaternionic Hermitian matrix, as a real-linear map.
Both spaces are the zero space when `m = 0`. -/
def quaternionHermitianOfParamₗ :
    QuaternionHermitianParam m →ₗ[ℝ] QuaternionHermitian m where
  toFun p := ⟨quaternionHermitianMatrix m p, quaternionHermitianMatrix_mem m p⟩
  map_add' p q := Subtype.ext (quaternionHermitianMatrix_add m p q)
  map_smul' r p := Subtype.ext (quaternionHermitianMatrix_smul m r p)

/-- The matrix underlying the coordinate construction. -/
lemma quaternionHermitianOfParamₗ_apply (p : QuaternionHermitianParam m) :
    (quaternionHermitianOfParamₗ m p : Matrix (Fin m) (Fin m) (Quaternion ℝ)) =
      quaternionHermitianMatrix m p := by
  rw [quaternionHermitianOfParamₗ]
  rfl

/-- Real diagonal entries and upper-triangular quaternion coordinates of a
Hermitian matrix. -/
def quaternionHermitianToParamₗ : QuaternionHermitian m →ₗ[ℝ] QuaternionHermitianParam m where
  toFun A := (fun i => (A.1 i i).re, fun q => quaternionToTuple (A.1 q.1.1 q.1.2))
  map_add' A B := by
    refine Prod.ext ?_ ?_
    · ext i
      simp
    · refine funext fun q => ?_
      simp
  map_smul' r A := by
    refine Prod.ext ?_ ?_
    · ext i
      simp
    · refine funext fun q => ?_
      simp

/-- The diagonal coordinate is the real part of the diagonal entry. -/
lemma quaternionHermitianToParamₗ_apply_fst (A : QuaternionHermitian m) (i : Fin m) :
    (quaternionHermitianToParamₗ m A).1 i = (A.1 i i).re := by
  simp [quaternionHermitianToParamₗ]

/-- An upper-triangular coordinate is the four real components of that entry. -/
lemma quaternionHermitianToParamₗ_apply_snd (A : QuaternionHermitian m)
    (q : QuaternionStrictUpper m) :
    (quaternionHermitianToParamₗ m A).2 q = quaternionToTuple (A.1 q.1.1 q.1.2) := by
  simp [quaternionHermitianToParamₗ]

/-- Reassembling coordinates recovers the Hermitian matrix. -/
lemma quaternionHermitian_ofParam_toParam (A : QuaternionHermitian m) :
    quaternionHermitianOfParamₗ m (quaternionHermitianToParamₗ m A) = A := by
  refine Subtype.ext (Matrix.ext fun i j => ?_)
  rcases lt_trichotomy i j with hij | rfl | hij
  · rw [quaternionHermitianOfParamₗ_apply, quaternionHermitianMatrix_apply_lt m _ hij,
      quaternionHermitianToParamₗ_apply_snd, LinearEquiv.symm_apply_apply]
  · rw [quaternionHermitianOfParamₗ_apply, quaternionHermitianMatrix_apply_eq,
      quaternionHermitianToParamₗ_apply_fst]
    exact (Quaternion.star_eq_self.mp (star_apply_quaternionHermitian m A i i)).symm
  · rw [quaternionHermitianOfParamₗ_apply, quaternionHermitianMatrix_apply_gt m _ hij,
      quaternionHermitianToParamₗ_apply_snd, LinearEquiv.symm_apply_apply,
      star_apply_quaternionHermitian]

/-- Reading coordinates from the matrix they determine recovers the coordinates. -/
lemma quaternionHermitian_toParam_ofParam (p : QuaternionHermitianParam m) :
    quaternionHermitianToParamₗ m (quaternionHermitianOfParamₗ m p) = p := by
  refine Prod.ext ?_ ?_
  · ext i
    rw [quaternionHermitianToParamₗ_apply_fst, quaternionHermitianOfParamₗ_apply,
      quaternionHermitianMatrix_apply_eq, Quaternion.re_coe]
  · refine funext fun q => ?_
    rw [quaternionHermitianToParamₗ_apply_snd, quaternionHermitianOfParamₗ_apply,
      quaternionHermitianMatrix_apply_lt m p q.2, LinearEquiv.apply_symm_apply]

/-- Quaternionic Hermitian matrices are the real diagonal together with an
arbitrary quaternion on each strict upper-triangular position. -/
def quaternionHermitianLinearEquiv :
    QuaternionHermitian m ≃ₗ[ℝ] QuaternionHermitianParam m :=
  LinearEquiv.ofLinearMap (quaternionHermitianToParamₗ m) (quaternionHermitianOfParamₗ m)
    (LinearMap.ext fun p => quaternionHermitian_toParam_ofParam m p)
    (LinearMap.ext fun A => quaternionHermitian_ofParam_toParam m A)

/-- There are `m.choose 2` strict upper-triangular positions, including zero when
`m < 2`. -/
lemma card_quaternionStrictUpper : Fintype.card (QuaternionStrictUpper m) = m.choose 2 := by
  rw [Fintype.card_subtype, Fintype.card_product_filter_lt, Fintype.card_fin]

/-- Four real coordinates on each strict upper-triangular position. -/
lemma finrank_quaternionStrictUpper_arrow :
    Module.finrank ℝ (QuaternionStrictUpper m → Fin 4 → ℝ) = 4 * m.choose 2 := by
  rw [LinearEquiv.finrank_eq (LinearEquiv.curry ℝ ℝ (QuaternionStrictUpper m) (Fin 4)).symm,
    Module.finrank_fintype_fun_eq_card, Fintype.card_prod, Fintype.card_fin,
    card_quaternionStrictUpper, mul_comm]

/-- One real diagonal parameter and four real parameters on each of the
`m.choose 2` strict upper-triangular entries. Both sides are zero at `m = 0`. -/
lemma add_four_mul_choose_two : m + 4 * m.choose 2 = m * (2 * m - 1) := by
  have htwo : 2 * m.choose 2 = m * (m - 1) := by
    rw [Nat.choose_two_right, Nat.mul_div_cancel' (Nat.even_mul_pred_self m).two_dvd]
  have hfour : 4 * m.choose 2 = 2 * (m * (m - 1)) := by
    rw [← htwo, ← Nat.mul_assoc]
  rw [hfour]
  cases m with
  | zero => rfl
  | succ m =>
    simp only [Nat.add_sub_cancel]
    have hsub : 2 * (m + 1) - 1 = 2 * m + 1 := by
      rw [Nat.mul_add, Nat.mul_one, Nat.add_sub_assoc (Nat.succ_le_succ (Nat.zero_le 1))]
    rw [hsub]
    have hmul : 2 * ((m + 1) * m) = (m + 1) * (2 * m) := by
      rw [← Nat.mul_assoc, Nat.mul_comm 2 (m + 1), Nat.mul_assoc]
    rw [hmul, Nat.add_comm, ← Nat.mul_add_one]

/-- The coordinate space has one real summand per diagonal entry and four per
strict upper-triangular entry. -/
lemma finrank_quaternionHermitianParam :
    Module.finrank ℝ (QuaternionHermitianParam m) = m + 4 * m.choose 2 := by
  rw [Module.finrank_prod, Module.finrank_fin_fun, finrank_quaternionStrictUpper_arrow]

/-- Dimension over the reals of quaternionic Hermitian matrices of size `m`.
The count `m * (2 * m - 1)` is the number of real diagonal entries plus four
real components for each conjugate pair off the diagonal. Both sides are zero
when `m = 0`. -/
theorem finrank_quaternionHermitian (m : ℕ) :
    Module.finrank ℝ (selfAdjoint.submodule ℝ (Matrix (Fin m) (Fin m) (Quaternion ℝ))) =
      m * (2 * m - 1) := by
  rw [LinearEquiv.finrank_eq (quaternionHermitianLinearEquiv m), finrank_quaternionHermitianParam,
    add_four_mul_choose_two]

end SFMAT
