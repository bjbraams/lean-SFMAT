module

public import SFMAT.Hypergeometric.Basic

/-!
# Convergence, termination and orthogonal averages

## Main results

* `SFMAT.summable_pfqTerm_norm`: with at most as many upper as lower parameters the series
  converges absolutely at every symmetric argument.
* `SFMAT.pfqTerm_eq_zero_of_neg_nat`: an upper parameter `-N` terminates the series after weight
  `m N`.
* `SFMAT.hasSum_pfqTerm_etr`: `₀F₀(X) = etr X`.
* `SFMAT.hasIntegral_pfq_sqrtConj`: in the entire case the two-argument series is the orthogonal
  average of the one-argument series.

## References

* DLMF §35.8.
-/

public noncomputable section

namespace SFMAT

open Finset

variable {m : ℕ} {A B : List ℂ} {X Y : Mat m}

/-- With at most as many upper as lower parameters the series converges absolutely at every
symmetric argument, with the norm taken before grouping by weight. -/
theorem summable_pfqTerm_norm (hb : LowerAdmissible m (1 / 2) B) (hp : A.length ≤ B.length)
    (hx : X.IsHermitian) :
    Summable fun k : ℕ =>
      ∑ κ ∈ partitions m k, ‖hypergeometricCoeff (1 / 2) A B κ * zonal κ X / k.factorial‖ := by
  sorry

/-- An upper parameter `-N` makes every homogeneous term of weight above `m N` vanish. -/
theorem pfqTerm_eq_zero_of_neg_nat [NeZero m] (N k : ℕ) (hn : -(N : ℂ) ∈ A) (hk : m * N < k)
    (B : List ℂ) (X : Mat m) : pfqTerm A B X k = 0 := by
  rw [pfqTerm_def]
  refine sum_eq_zero fun κ hκ => ?_
  obtain ⟨hmono, hsum⟩ := mem_partitions.mp hκ
  have hhead : N < κ 0 := by
    by_contra h
    have hle : ∑ i, κ i ≤ ∑ _i : Fin m, N :=
      sum_le_sum fun i _ => (hmono (Fin.zero_le i)).trans (Nat.not_lt.mp h)
    rw [sum_const, card_univ, Fintype.card_fin, smul_eq_mul] at hle
    omega
  have hshift : partitionPochhammer (1 / 2) (-(N : ℂ)) κ = 0 := by
    rw [partitionPochhammer_def]
    refine prod_eq_zero (mem_univ (0 : Fin m)) (prod_eq_zero (mem_range.mpr hhead) ?_)
    simp
  have hnum : (A.map fun a => partitionPochhammer (1 / 2) a κ).prod = 0 :=
    List.prod_eq_zero (List.mem_map.mpr ⟨-(N : ℂ), hn, hshift⟩)
  rw [hypergeometricCoeff_def, hnum, zero_div, zero_mul, zero_div]

/-- With no parameters the series sums to the trace exponential. -/
theorem hasSum_pfqTerm_etr (hx : X.IsHermitian) : HasSum (pfqTerm [] [] X) (etr X) := by
  sorry

/-- In the entire case the two-argument series is the orthogonal average of the one-argument
series. -/
theorem hasIntegral_pfq_sqrtConj (hb : LowerAdmissible m (1 / 2) B) (hp : A.length ≤ B.length)
    (hx : X.PosSemidef) (hy : Y.IsHermitian) :
    HasIntegral (orthogonalHaar m)
      (fun U => pfq A B (sqrtConj X ((U : Mat m) * Y * Matrix.transpose (U : Mat m))))
      (pfq₂ A B X Y) := by
  sorry

end SFMAT
