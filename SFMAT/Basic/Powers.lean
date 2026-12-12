module

public import SFMAT.Cone.Basic
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Analysis.SpecialFunctions.Pow.Complex

/-!
# Leading minors and generalized powers

The generalized power of a matrix is a product of powers of its leading principal minors. With
natural exponents taken from a partition it is the principal power whose orthogonal average is
the spherical polynomial; with complex exponents it is the character of the lower triangular
group that occurs in the vector gamma integral.

## Main definitions

* `SFMAT.leadingMinor X i`: the leading principal minor of order `i + 1`.
* `SFMAT.principalPower κ X = ∏ i, Δᵢ(X) ^ (κ i - κ (i + 1))` for a partition `κ`, with `κ m = 0`.
* `SFMAT.vectorPower s X = ∏ i, Δᵢ(X) ^ (s i - s (i + 1))` for complex exponents `s`.

## Main results

* `SFMAT.leadingMinor_last`: the last leading minor is the determinant.
* `SFMAT.principalPower_const`: a rectangular partition gives a power of the determinant.
* `SFMAT.principalPower_zero_right`: a nonempty diagram has principal power zero at the zero
  matrix.
* `SFMAT.vectorPower_natCast`: natural exponents from an antitone vector give the principal power.
* `SFMAT.vectorPower_const`: a constant exponent gives a power of the determinant.

## References

* Faraut and Korányi, *Analysis on Symmetric Cones*, Chapters VI and VII.
-/

public noncomputable section

namespace SFMAT

open Finset Matrix

variable {m : ℕ}

/-- The leading principal minor of order `i + 1`. -/
def leadingMinor (X : Mat m) (i : Fin m) : ℝ :=
  (X.submatrix (Fin.castLE i.isLt) (Fin.castLE i.isLt)).det

/-- The defining formula of `leadingMinor`. -/
theorem leadingMinor_def (X : Mat m) (i : Fin m) :
    leadingMinor X i = (X.submatrix (Fin.castLE i.isLt) (Fin.castLE i.isLt)).det := (rfl)

/-- Every leading minor of the identity is one. -/
@[simp] theorem leadingMinor_one (i : Fin m) : leadingMinor (1 : Mat m) i = 1 := by
  rw [leadingMinor_def, submatrix_one _ (Fin.castLE_injective _), det_one]

/-- Every leading minor of the zero matrix is zero. -/
@[simp] theorem leadingMinor_zero (i : Fin m) : leadingMinor (0 : Mat m) i = 0 := by
  have : Nonempty (Fin (i.val + 1)) := ⟨0⟩
  rw [leadingMinor_def]
  exact det_zero

/-- The first leading minor is the upper left entry. -/
theorem leadingMinor_first [NeZero m] (X : Mat m) : leadingMinor X 0 = X 0 0 := by
  have hcard : Fintype.card (Fin ((0 : Fin m).val + 1)) = 1 := by
    rw [Fin.val_zero, Nat.zero_add, Fintype.card_fin]
  have hcast : Fin.castLE (0 : Fin m).isLt (0 : Fin ((0 : Fin m).val + 1)) = 0 :=
    Fin.ext (by rw [Fin.val_castLE, Fin.val_zero, Fin.val_zero])
  rw [leadingMinor_def, det_eq_elem_of_card_eq_one hcard 0, submatrix_apply, hcast]

/-- The last leading minor is the determinant. -/
theorem leadingMinor_last {n : ℕ} (X : Mat (n + 1)) : leadingMinor X (Fin.last n) = X.det :=
  (rfl)

/-- The principal power `∏ i, Δᵢ(X) ^ (κ i - κ (i + 1))` of a partition, with `κ m = 0`. -/
def principalPower (κ : Fin m → ℕ) (X : Mat m) : ℝ :=
  ∏ i, leadingMinor X i ^ (κ i - if h : i.val + 1 < m then κ ⟨i.val + 1, h⟩ else 0)

/-- The defining formula of `principalPower`. -/
theorem principalPower_def (κ : Fin m → ℕ) (X : Mat m) :
    principalPower κ X =
      ∏ i, leadingMinor X i ^ (κ i - if h : i.val + 1 < m then κ ⟨i.val + 1, h⟩ else 0) := (rfl)

/-- Every principal power of the identity is one. -/
@[simp] theorem principalPower_one (κ : Fin m → ℕ) : principalPower κ (1 : Mat m) = 1 := by
  simp [principalPower_def]

/-- The empty diagram has principal power one. -/
@[simp] theorem principalPower_zero (X : Mat m) : principalPower (0 : Fin m → ℕ) X = 1 := by
  simp [principalPower_def]

/-- A rectangular partition with rows of length `N` gives the `N`-th power of the
determinant, also for `m = 0`. -/
theorem principalPower_const (N : ℕ) (Y : Mat m) : principalPower (fun _ => N) Y = Y.det ^ N := by
  rw [principalPower_def]
  cases m with
  | zero => simp
  | succ n =>
    rw [Fin.prod_univ_castSucc, prod_eq_one fun i _ => by
      rw [dite_eq_left (by simp), Nat.sub_self, pow_zero], one_mul,
      dite_eq_right (by simp), Nat.sub_zero, leadingMinor_last]

/-- A nonempty diagram, antitone or not, has principal power zero at the zero matrix: the last
nonzero row contributes a positive power of a vanishing minor. -/
theorem principalPower_zero_right {κ : Fin m → ℕ} (hκ : κ ≠ 0) :
    principalPower κ (0 : Mat m) = 0 := by
  obtain ⟨i, hi⟩ : ∃ i, κ i ≠ 0 := by
    by_contra h
    push Not at h
    exact hκ (funext h)
  set s := univ.filter fun t : Fin m => κ t ≠ 0
  have hs : s.Nonempty := ⟨i, by simp [s, hi]⟩
  have hj : κ (s.max' hs) ≠ 0 := (mem_filter.mp (s.max'_mem hs)).2
  have htail (t : Fin m) (ht : s.max' hs < t) : κ t = 0 := by
    by_contra hne
    exact lt_irrefl _ (ht.trans_le (s.le_max' t (by simp [s, hne])))
  have hexp : κ (s.max' hs) - (if h : (s.max' hs).val + 1 < m then
      κ ⟨(s.max' hs).val + 1, h⟩ else 0) ≠ 0 := by
    split_ifs with h
    · rw [htail ⟨(s.max' hs).val + 1, h⟩ (Fin.lt_def.mpr (Nat.lt_succ_self _))]
      omega
    · omega
  rw [principalPower_def]
  exact prod_eq_zero (mem_univ (s.max' hs)) (by rw [leadingMinor_zero, zero_pow hexp])

/-- The single box in the first row has principal power equal to the upper left entry. -/
theorem principalPower_single [NeZero m] (Y : Mat m) :
    principalPower (Pi.single 0 1) Y = Y 0 0 := by
  rw [principalPower_def, prod_eq_single_of_mem 0 (mem_univ 0) fun i _ hi => by
    rw [Pi.single_eq_of_ne hi, Nat.zero_sub, pow_zero], Pi.single_eq_same, leadingMinor_first]
  split_ifs with h
  · rw [Pi.single_eq_of_ne (by simp [Fin.ext_iff]), Nat.sub_zero, pow_one]
  · rw [Nat.sub_zero, pow_one]

/-- The generalized power `∏ i, Δᵢ(X) ^ (s i - s (i + 1))` with complex exponents and
`s m = 0`, using principal powers of the real minors. -/
def vectorPower (s : Fin m → ℂ) (X : Mat m) : ℂ :=
  ∏ i, (leadingMinor X i : ℂ) ^ (s i - if h : i.val + 1 < m then s ⟨i.val + 1, h⟩ else 0)

/-- The defining formula of `vectorPower`. -/
theorem vectorPower_def (s : Fin m → ℂ) (X : Mat m) :
    vectorPower s X =
      ∏ i, (leadingMinor X i : ℂ) ^ (s i - if h : i.val + 1 < m then s ⟨i.val + 1, h⟩ else 0) :=
  (rfl)

/-- Every generalized power of the identity is one. -/
@[simp] theorem vectorPower_one (s : Fin m → ℂ) : vectorPower s (1 : Mat m) = 1 := by
  simp [vectorPower_def]

/-- Natural exponents taken from an antitone vector give the principal power, at every matrix. -/
theorem vectorPower_natCast {κ : Fin m → ℕ} (hκ : Antitone κ) (X : Mat m) :
    vectorPower (fun i => (κ i : ℂ)) X = principalPower κ X := by
  rw [vectorPower_def, principalPower_def, Complex.ofReal_prod]
  refine prod_congr rfl fun i _ => ?_
  split_ifs with h
  · rw [← Nat.cast_sub (hκ (Fin.le_def.mpr (Nat.le_succ i.val) : i ≤ ⟨i.val + 1, h⟩)),
      Complex.cpow_natCast, Complex.ofReal_pow]
  · rw [sub_zero, Nat.sub_zero, Complex.cpow_natCast, Complex.ofReal_pow]

/-- A constant exponent gives the corresponding power of the determinant, also for `m = 0`. -/
theorem vectorPower_const (a : ℂ) (X : Mat m) : vectorPower (fun _ => a) X = detPow X a := by
  rw [vectorPower_def, detPow_def]
  cases m with
  | zero => simp
  | succ n =>
    rw [Fin.prod_univ_castSucc, prod_eq_one fun i _ => by
      rw [dite_eq_left (by simp), sub_self, Complex.cpow_zero], one_mul,
      dite_eq_right (by simp), sub_zero, leadingMinor_last]

end SFMAT
