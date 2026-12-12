module

public import SFMAT.Basic.Translation

/-!
# Translation and low-degree zonal polynomials

The binomial expansion uses spherical normalization, and the degree-two formulas
use trace normalization (DLMF §35.4).
-/

public noncomputable section

namespace SFMAT

variable {m k : ℕ} [NeZero m] {κ : Fin m → ℕ}

/-- The translated spherical polynomial has unique coordinates on the subdiagrams. -/
theorem existsUnique_translation (hk : κ ∈ shapes m k) :
    ∃! c, synth κ c = (fun X : SymMatrix m => spherical κ (1 + (X : Mat m))) := by
  sorry

/-- Evaluating the expansion at a symmetric matrix recovers the translate. -/
theorem synth_binomial (hk : κ ∈ shapes m k) :
    synth κ (binomial κ) = (fun X : SymMatrix m => spherical κ (1 + (X : Mat m))) := by
  rw [binomial_def]
  exact Function.invFun_eq (existsUnique_translation hk).exists

/-- At each weight the generalized coefficients sum to the ordinary binomial coefficient. -/
theorem sum_binomial_weight (hk : κ ∈ shapes m k) (j : ℕ) :
    (∑ μ : ↥(subshapes κ), if ∑ i, μ.val i = j then binomial κ μ else 0) =
      (k.choose j : ℂ) := by
  sorry

/-- The one-row quadratic zonal polynomial for real symmetric matrices. -/
theorem zonal_two {X : Mat m} (hx : X.IsHermitian) :
    zonal (fun i => if i.val = 0 then 2 else 0) X =
      ((X.trace : ℂ) ^ 2 + 2 * (X ^ 2).trace) / 3 := by
  sorry

/-- The two-row quadratic zonal polynomial requires at least two rows. -/
theorem zonal_one_one (hm : 2 ≤ m) {X : Mat m} (hx : X.IsHermitian) :
    zonal (fun i => if i.val < 2 then 1 else 0) X =
      2 * ((X.trace : ℂ) ^ 2 - (X ^ 2).trace) / 3 := by
  sorry

omit [NeZero m] in
/-- The hook product gives the value at the identity in trace normalization. -/
theorem zonal_one (hk : κ ∈ shapes m k) : zonal κ 1 = zonalMass κ := by
  -- `hk` is the shape hypothesis of the trace normalization (DLMF §35.4).
  rw [zonal_def, spherical_one, mul_one]

end SFMAT
