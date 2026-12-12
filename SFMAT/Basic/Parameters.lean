module

public import Mathlib.Basic.Complex.Basic
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Algebra.BigOperators.Group.Finset.Defs

/-!
# Partitions and hypergeometric coefficients

Zero-padded partitions follow DLMF.MatrixArgument.Basic (§35.4).
The shift is variable so the same product applies to Jack coefficients.
Weight zero consists of the empty diagram alone, with coefficient one.
-/

public noncomputable section

namespace SFMAT

open Finset

variable {m : ℕ}

/-- Partitions of weight k with at most m rows, in the convention of DLMF §35.4. -/
def shapes (m k : ℕ) : Finset (Fin m → ℕ) :=
  (Fintype.piFinset fun _ : Fin m => range (k + 1)).filter fun κ =>
    (∀ i j : Fin m, i ≤ j → κ j ≤ κ i) ∧ ∑ j, κ j = k

/-- Filter the bounded row vectors by order and total weight. -/
theorem shapes_def (m k : ℕ) :
    shapes m k =
      (Fintype.piFinset fun _ : Fin m => range (k + 1)).filter fun κ =>
        (∀ i j : Fin m, i ≤ j → κ j ≤ κ i) ∧ ∑ j, κ j = k := by
  unfold shapes
  rfl

/-- The generalized rising factorial, including at zeros of the polynomial. -/
def shifted (θ a : ℂ) (κ : Fin m → ℕ) : ℂ :=
  ∏ i, ∏ j ∈ range (κ i), (a - θ * i.val + j)

/-- Each box contributes a linear factor in the parameter. -/
theorem shifted_def (θ a : ℂ) (κ : Fin m → ℕ) :
    shifted θ a κ =
      ∏ i, ∏ j ∈ range (κ i), (a - θ * i.val + j) := by
  unfold shifted
  rfl

/-- An empty diagram contributes one, even at exceptional parameters. -/
@[simp] theorem shifted_zero (θ a : ℂ) : shifted θ a (0 : Fin m → ℕ) = 1 := by
  simp [shifted]

/-- Weight zero admits only the empty diagram. -/
theorem shapes_zero (m : ℕ) : shapes m 0 = {0} := by
  refine Finset.eq_singleton_iff_unique_mem.mpr ⟨?_, ?_⟩
  · rw [shapes_def, mem_filter, Fintype.mem_piFinset]
    exact ⟨fun i => by simp, fun i j _ => by simp, by simp⟩
  · intro κ hκ
    rw [shapes_def, mem_filter, Fintype.mem_piFinset] at hκ
    rcases hκ with ⟨hbound, -, -⟩
    funext i
    exact Nat.lt_one_iff.mp (mem_range.mp (hbound i))

/-- Every lower parameter avoids all nonpositive integer shifts in every row. -/
def Regular (m : ℕ) (θ : ℂ) (B : List ℂ) : Prop :=
  ∀ b ∈ B, ∀ i : Fin m, ∀ j : ℕ, b - θ * i.val + j ≠ 0

/-- Admissibility excludes zeros of all box factors. -/
theorem Regular_iff (m : ℕ) (θ : ℂ) (B : List ℂ) :
    Regular m θ B ↔
      ∀ b ∈ B, ∀ i : Fin m, ∀ j : ℕ, b - θ * i.val + j ≠ 0 := Iff.rfl

/-- An empty lower list has no poles. -/
@[simp] theorem regular_nil (m : ℕ) (θ : ℂ) : Regular m θ [] := by
  simp [Regular]

/-- Ratio of rising factorials before division by the weight factorial. -/
def weight (θ : ℂ) (A B : List ℂ) (κ : Fin m → ℕ) : ℂ :=
  (A.map fun a => shifted θ a κ).prod / (B.map fun b => shifted θ b κ).prod

/-- The upper and lower lists contribute separate products. -/
theorem weight_def (θ : ℂ) (A B : List ℂ) (κ : Fin m → ℕ) :
    weight θ A B κ =
      (A.map fun a => shifted θ a κ).prod / (B.map fun b => shifted θ b κ).prod := by
  unfold weight
  rfl

/-- With both lists empty every shape has unit coefficient. -/
@[simp] theorem weight_nil (θ : ℂ) (κ : Fin m → ℕ) : weight θ [] [] κ = 1 := by
  simp [weight]

/-- An empty diagram has coefficient one for every parameter list. -/
theorem weight_zero (θ : ℂ) (A B : List ℂ) : weight θ A B (0 : Fin m → ℕ) = 1 := by
  simp [weight_def, shifted_zero]

end SFMAT
