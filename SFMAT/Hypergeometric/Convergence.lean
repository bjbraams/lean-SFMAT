module

public import SFMAT.Basic.Series
import Mathlib.Algebra.BigOperators.GroupWithZero.Finset
import Mathlib.Algebra.BigOperators.Ring.List

/-!
# One and two matrix arguments

Convergence in the entire case, termination and orthogonal averaging
for hypergeometric series (DLMF §35.7).
-/

public noncomputable section

namespace SFMAT

open Finset

variable {m : ℕ} [NeZero m] {A B : List ℂ} {X Y : Mat m}

/-- For at most as many upper as lower parameters the series converges absolutely
on every symmetric argument, with the norm taken before grouping by weight. -/
theorem pfq_summable (hb : Regular m (1 / 2) B) (hp : A.length ≤ B.length)
    (hx : X.IsHermitian) :
    Summable fun k : ℕ =>
      ∑ κ ∈ shapes m k, ‖weight (1 / 2) A B κ * zonal κ X / k.factorial‖ := by
  sorry

/-- A nonpositive integral upper parameter cuts off the series after weight mN. -/
theorem term_eq_zero_of_neg_nat (N k : ℕ) (hn : -(N : ℂ) ∈ A) (hk : m * N < k)
    (B : List ℂ) (X : Mat m) : term A B X k = 0 := by
  rw [term_def]
  refine sum_eq_zero fun κ hκ => ?_
  rw [shapes_def, mem_filter] at hκ
  rcases hκ with ⟨-, hmono, hsum⟩
  have hhead : N < κ 0 := by
    by_contra h
    have h0 : κ 0 ≤ N := Nat.not_lt.mp h
    have hall (i : Fin m) : κ i ≤ N := (hmono 0 i (Fin.zero_le i)).trans h0
    have hconst : ∑ i : Fin m, N = m * N := by
      rw [sum_const, card_univ, Fintype.card_fin]
      rfl
    have hle : ∑ i, κ i ≤ m * N := (sum_le_sum fun i _ => hall i).trans_eq hconst
    omega
  have hshift : shifted (1 / 2) (-(N : ℂ)) κ = 0 := by
    rw [shifted_def]
    refine prod_eq_zero (mem_univ (0 : Fin m)) ?_
    refine prod_eq_zero (mem_range.mpr hhead) ?_
    simp only [Fin.val_zero, Nat.cast_zero, mul_zero, sub_zero]
    exact neg_add_cancel (N : ℂ)
  have hnum : (A.map fun a => shifted (1 / 2) a κ).prod = 0 :=
    List.prod_eq_zero (List.mem_map.mpr ⟨-(N : ℂ), hn, hshift⟩)
  rw [weight_def, hnum, zero_div, zero_mul, zero_div]

/-- An empty pair of parameter lists gives the trace exponential. -/
theorem hasSum_etr (hx : X.IsHermitian) : HasSum (term [] [] X) (etr X) := by
  sorry

/-- In the entire case the two-argument series is an orthogonal average. -/
theorem pfq₂_average (hb : Regular m (1 / 2) B) (hp : A.length ≤ B.length)
    (hx : X.PosSemidef) (hy : Y.IsHermitian) :
    Eval (orthogonalHaar m)
      (fun U => pfq A B (sand X ((U : Mat m) * Y * Matrix.transpose (U : Mat m))))
      (pfq₂ A B X Y) := by
  sorry

end SFMAT
