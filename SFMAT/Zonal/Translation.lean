module

public import SFMAT.Zonal.Basic

/-!
# Translation and low-degree zonal polynomials

## Main results

* `SFMAT.existsUnique_translation` and `SFMAT.sphericalSum_binomial`: the translate
  `X ↦ Φκ(1 + X)` has a unique expansion in the spherical polynomials of the subpartitions of
  `κ`, whose coefficients are the generalized binomial coefficients.
* `SFMAT.sum_binomial_eq_choose`: the coefficients of weight `j` add up to `k.choose j`.
* `SFMAT.zonal_two` and `SFMAT.zonal_one_one`: the zonal polynomials of weight two.

## References

* DLMF §35.4.
* Faraut and Korányi, *Analysis on Symmetric Cones*, Chapter XII.
-/

public noncomputable section

namespace SFMAT

variable {m k : ℕ} {κ : Fin m → ℕ}

/-- The translated spherical polynomial has unique coordinates on the subpartitions. -/
theorem existsUnique_translation (hκ : Antitone κ) :
    ∃! c, sphericalSum κ c = (fun X : SymMatrix m => spherical κ (1 + (X : Mat m))) := by
  sorry

/-- The generalized binomial coefficients are the coordinates of the translate. -/
theorem sphericalSum_binomial (hκ : Antitone κ) :
    sphericalSum κ (binomial κ) = (fun X : SymMatrix m => spherical κ (1 + (X : Mat m))) := by
  rw [binomial_def]
  exact Function.invFun_eq (existsUnique_translation hκ).exists

/-- At each weight `j` the generalized binomial coefficients of a partition of `k` add up to the
ordinary binomial coefficient. -/
theorem sum_binomial_eq_choose (hk : κ ∈ partitions m k) (j : ℕ) :
    (∑ μ : ↥(subpartitions κ), if ∑ i, μ.val i = j then binomial κ μ else 0) =
      (k.choose j : ℂ) := by
  sorry

/-- The zonal polynomial of the one-row partition `(2)` of a real symmetric matrix. -/
theorem zonal_two [NeZero m] {X : Mat m} (hx : X.IsHermitian) :
    zonal (fun i => if i.val = 0 then 2 else 0) X =
      ((X.trace : ℂ) ^ 2 + 2 * (X ^ 2).trace) / 3 := by
  sorry

/-- The zonal polynomial of the two-row partition `(1, 1)` of a real symmetric matrix of size at
least two. -/
theorem zonal_one_one (hm : 2 ≤ m) {X : Mat m} (hx : X.IsHermitian) :
    zonal (fun i => if i.val < 2 then 1 else 0) X =
      2 * ((X.trace : ℂ) ^ 2 - (X ^ 2).trace) / 3 := by
  sorry

end SFMAT
