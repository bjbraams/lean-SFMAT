module

public import Mathlib.Basic.Complex.Basic
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
import Mathlib.Algebra.BigOperators.GroupWithZero.Finset
import Mathlib.Algebra.BigOperators.Ring.List
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise

/-!
# Partitions and hypergeometric coefficients

Partitions with at most `m` parts are stored as antitone vectors `κ : Fin m → ℕ`, padded with
zeros. This file defines the finite set of partitions of a given weight, the generalized
Pochhammer symbol of a partition, and the coefficients of hypergeometric series of matrix
argument.

## Main definitions

* `SFMAT.partitions m k`: the partitions of `k` with at most `m` parts.
* `SFMAT.partitionPochhammer θ a κ = ∏ i, ∏ j < κ i, (a - θ i + j)`: the generalized Pochhammer
  symbol. The shift `θ` is the reciprocal of the Jack parameter; the real symmetric case is
  `θ = 1 / 2` and the complex Hermitian case is `θ = 1`.
* `SFMAT.LowerAdmissible m θ B`: no lower parameter in the list `B` meets a zero of a
  generalized Pochhammer symbol.
* `SFMAT.hypergeometricCoeff θ A B κ`: the quotient of the Pochhammer symbols of the upper
  parameters `A` by those of the lower parameters `B`.

## Main results

* `SFMAT.mem_partitions`: a vector is a partition of `k` exactly when it is antitone with sum `k`.
* `SFMAT.partitions_zero` and `SFMAT.partitions_one`: the partitions of weight zero and one.
* `SFMAT.partitionPochhammer_update_succ` and `SFMAT.hypergeometricCoeff_update_succ`: the
  effect of adding a box to a row.
* `SFMAT.hypergeometricCoeff_cons_cons`: cancellation of a common admissible parameter.
* `SFMAT.hypergeometricCoeff_perm`: the coefficients depend only on the parameter multisets.

## References

* DLMF §35.4. Zero-padded partitions follow `lean-DLMF/DLMF/MatrixArgument/Basic.lean`.
* Koev and Edelman, *The efficient evaluation of the hypergeometric function of a matrix
  argument*, for the box updates.
-/

public noncomputable section

namespace SFMAT

open Finset

variable {m : ℕ}

/-! ### Partitions -/

/-- The partitions of `k` with at most `m` parts, as zero-padded antitone vectors (DLMF §35.4). -/
def partitions (m k : ℕ) : Finset (Fin m → ℕ) :=
  (Fintype.piFinset fun _ : Fin m => range (k + 1)).filter fun κ =>
    (∀ i j : Fin m, i ≤ j → κ j ≤ κ i) ∧ ∑ j, κ j = k

/-- The defining formula of `partitions`. -/
theorem partitions_def (m k : ℕ) :
    partitions m k =
      (Fintype.piFinset fun _ : Fin m => range (k + 1)).filter fun κ =>
        (∀ i j : Fin m, i ≤ j → κ j ≤ κ i) ∧ ∑ j, κ j = k := (rfl)

/-- A vector is a partition of `k` exactly when it is antitone and sums to `k`. -/
theorem mem_partitions {k : ℕ} {κ : Fin m → ℕ} :
    κ ∈ partitions m k ↔ Antitone κ ∧ ∑ j, κ j = k := by
  rw [partitions_def, mem_filter, Fintype.mem_piFinset]
  refine ⟨fun ⟨_, h, hs⟩ => ⟨fun i j hij => h i j hij, hs⟩, fun ⟨h, hs⟩ => ⟨fun i => ?_,
    fun i j hij => h hij, hs⟩⟩
  rw [mem_range, Nat.lt_succ_iff, ← hs]
  exact single_le_sum (fun _ _ => Nat.zero_le _) (mem_univ i)

/-- Weight zero admits only the empty diagram. -/
theorem partitions_zero (m : ℕ) : partitions m 0 = {0} := by
  ext κ
  rw [mem_partitions, mem_singleton, sum_eq_zero_iff]
  refine ⟨fun ⟨_, h⟩ => funext fun i => h i (mem_univ i), ?_⟩
  rintro rfl
  exact ⟨fun _ _ _ => le_rfl, fun _ _ => rfl⟩

/-- Weight one admits only the single box in the first row. -/
theorem partitions_one [NeZero m] : partitions m 1 = {Pi.single 0 1} := by
  ext κ
  rw [mem_partitions, mem_singleton]
  constructor
  · rintro ⟨hκ, hs⟩
    have h0 (i : Fin m) (hi : i ≠ 0) : κ i = 0 := by
      have h1 : κ i + κ 0 ≤ ∑ j, κ j := by
        rw [← sum_pair hi]
        exact sum_le_sum_of_subset (subset_univ _)
      have h2 := hκ (Fin.zero_le i)
      omega
    funext i
    by_cases hi : i = 0
    · subst hi
      rw [← add_sum_erase _ _ (mem_univ 0),
        sum_eq_zero fun j hj => h0 j (ne_of_mem_erase hj)] at hs
      simpa using hs
    · rw [Pi.single_eq_of_ne hi, h0 i hi]
  · rintro rfl
    refine ⟨fun i j hij => ?_, by rw [Finset.sum_pi_single']; simp⟩
    by_cases hj : j = 0
    · subst hj
      rw [le_antisymm hij (Fin.zero_le i)]
    · rw [Pi.single_eq_of_ne hj]
      exact Nat.zero_le _

/-! ### Generalized Pochhammer symbols -/

/-- The generalized Pochhammer symbol `∏ i, ∏ j < κ i, (a - θ i + j)` of a partition, including
at the zeros of the polynomial (DLMF §35.4). -/
def partitionPochhammer (θ a : ℂ) (κ : Fin m → ℕ) : ℂ :=
  ∏ i, ∏ j ∈ range (κ i), (a - θ * i.val + j)

/-- The defining formula of `partitionPochhammer`. -/
theorem partitionPochhammer_def (θ a : ℂ) (κ : Fin m → ℕ) :
    partitionPochhammer θ a κ = ∏ i, ∏ j ∈ range (κ i), (a - θ * i.val + j) := (rfl)

/-- The empty diagram has Pochhammer symbol one, even at exceptional parameters. -/
@[simp] theorem partitionPochhammer_zero (θ a : ℂ) :
    partitionPochhammer θ a (0 : Fin m → ℕ) = 1 := by
  simp [partitionPochhammer]

/-- The single box in the first row has Pochhammer symbol equal to the parameter. -/
@[simp] theorem partitionPochhammer_single [NeZero m] (θ a : ℂ) :
    partitionPochhammer θ a (Pi.single 0 1 : Fin m → ℕ) = a := by
  rw [partitionPochhammer_def, prod_eq_single_of_mem 0 (mem_univ 0) fun i _ hi => by
    rw [Pi.single_eq_of_ne hi, prod_range_zero]]
  simp

/-- Adding a box to row `i` multiplies the Pochhammer symbol by the content factor of the new
box, including at zeros. -/
theorem partitionPochhammer_update_succ (θ a : ℂ) (κ : Fin m → ℕ) (i : Fin m) :
    partitionPochhammer θ a (Function.update κ i (κ i + 1)) =
      partitionPochhammer θ a κ * (a - θ * i.val + κ i) := by
  rw [partitionPochhammer_def, partitionPochhammer_def,
    ← mul_prod_erase _ _ (mem_univ i), ← mul_prod_erase _ (fun t =>
      ∏ j ∈ range (κ t), (a - θ * t.val + j)) (mem_univ i),
    Function.update_self, prod_range_succ, mul_right_comm]
  congr 2
  exact prod_congr rfl fun t ht => by rw [Function.update_of_ne (mem_erase.mp ht).1]

/-- No lower parameter in `B` meets a zero `a - θ i + j = 0` of a Pochhammer symbol. -/
def LowerAdmissible (m : ℕ) (θ : ℂ) (B : List ℂ) : Prop :=
  ∀ b ∈ B, ∀ i : Fin m, ∀ j : ℕ, b - θ * i.val + j ≠ 0

/-- The defining condition of `LowerAdmissible`. -/
theorem lowerAdmissible_iff (m : ℕ) (θ : ℂ) (B : List ℂ) :
    LowerAdmissible m θ B ↔ ∀ b ∈ B, ∀ i : Fin m, ∀ j : ℕ, b - θ * i.val + j ≠ 0 := Iff.rfl

/-- The empty list of lower parameters is admissible. -/
@[simp] theorem lowerAdmissible_nil (m : ℕ) (θ : ℂ) : LowerAdmissible m θ [] := by
  simp [LowerAdmissible]

/-- Every Pochhammer symbol of an admissible lower parameter is nonzero. -/
theorem LowerAdmissible.partitionPochhammer_ne_zero {θ b : ℂ} {B : List ℂ}
    (h : LowerAdmissible m θ B) (hb : b ∈ B) (κ : Fin m → ℕ) :
    partitionPochhammer θ b κ ≠ 0 :=
  prod_ne_zero_iff.mpr fun i _ => prod_ne_zero_iff.mpr fun j _ => h b hb i j

/-! ### Hypergeometric coefficients -/

/-- The quotient of the Pochhammer symbols of the upper parameters `A` by those of the lower
parameters `B`, before division by the weight factorial (DLMF §35.4). -/
def hypergeometricCoeff (θ : ℂ) (A B : List ℂ) (κ : Fin m → ℕ) : ℂ :=
  (A.map fun a => partitionPochhammer θ a κ).prod / (B.map fun b => partitionPochhammer θ b κ).prod

/-- The defining formula of `hypergeometricCoeff`. -/
theorem hypergeometricCoeff_def (θ : ℂ) (A B : List ℂ) (κ : Fin m → ℕ) :
    hypergeometricCoeff θ A B κ =
      (A.map fun a => partitionPochhammer θ a κ).prod /
        (B.map fun b => partitionPochhammer θ b κ).prod := (rfl)

/-- With both parameter lists empty every coefficient is one. -/
@[simp] theorem hypergeometricCoeff_nil (θ : ℂ) (κ : Fin m → ℕ) :
    hypergeometricCoeff θ [] [] κ = 1 := by
  simp [hypergeometricCoeff]

/-- The empty diagram has coefficient one for all parameter lists. -/
@[simp] theorem hypergeometricCoeff_zero (θ : ℂ) (A B : List ℂ) :
    hypergeometricCoeff θ A B (0 : Fin m → ℕ) = 1 := by
  simp [hypergeometricCoeff_def]

/-- The single box in the first row has coefficient `∏ A / ∏ B`. -/
theorem hypergeometricCoeff_single [NeZero m] (θ : ℂ) (A B : List ℂ) :
    hypergeometricCoeff θ A B (Pi.single 0 1 : Fin m → ℕ) = A.prod / B.prod := by
  simp [hypergeometricCoeff_def]

/-- The coefficients depend only on the multisets of upper and lower parameters. -/
theorem hypergeometricCoeff_perm (θ : ℂ) {A A' B B' : List ℂ} (hA : A.Perm A') (hB : B.Perm B')
    (κ : Fin m → ℕ) : hypergeometricCoeff θ A B κ = hypergeometricCoeff θ A' B' κ := by
  rw [hypergeometricCoeff_def, hypergeometricCoeff_def, (hA.map _).prod_eq, (hB.map _).prod_eq]

/-- Cancelling an admissible common parameter preserves every coefficient, including the
coefficients that vanish because of an upper parameter. -/
theorem hypergeometricCoeff_cons_cons {θ c : ℂ} (A B : List ℂ) (hc : LowerAdmissible m θ [c])
    (κ : Fin m → ℕ) :
    hypergeometricCoeff θ (c :: A) (c :: B) κ = hypergeometricCoeff θ A B κ := by
  rw [hypergeometricCoeff_def, hypergeometricCoeff_def, List.map_cons, List.map_cons,
    List.prod_cons, List.prod_cons]
  exact mul_div_mul_left _ _ (hc.partitionPochhammer_ne_zero (List.mem_singleton_self c) κ)

/-- Adding a box to row `i` multiplies a coefficient by a quotient of content factors. The
identity also holds for the totalized quotient at exceptional parameters. -/
theorem hypergeometricCoeff_update_succ (θ : ℂ) (A B : List ℂ) (κ : Fin m → ℕ) (i : Fin m) :
    hypergeometricCoeff θ A B (Function.update κ i (κ i + 1)) = hypergeometricCoeff θ A B κ *
      ((A.map fun a => a - θ * i.val + κ i).prod / (B.map fun b => b - θ * i.val + κ i).prod) := by
  simp only [hypergeometricCoeff_def, partitionPochhammer_update_succ, List.prod_map_mul,
    div_mul_div_comm]

end SFMAT
