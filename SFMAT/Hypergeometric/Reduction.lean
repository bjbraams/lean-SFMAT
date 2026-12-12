module

public import SFMAT.Hypergeometric.Basic

/-!
# Rank reduction and the scalar Bessel series

## Main results

* `SFMAT.pfqTerm_diagonal_pad`: padding a diagonal argument with zeros leaves every homogeneous
  term unchanged.
* `SFMAT.besselJ_scalar`: in rank one `SFMAT.besselJ` is the power series
  `∑ (-x) ^ k / (k! (b)ₖ)`.

## References

* DLMF §§35.5 and 35.8.
-/

public noncomputable section

namespace SFMAT

/-- Padding a diagonal argument with zeros leaves every homogeneous term unchanged, for all
parameters. -/
theorem pfqTerm_diagonal_pad {m l : ℕ} (hl : l ≤ m) (x : Fin l → ℝ) (A B : List ℂ) (k : ℕ) :
    pfqTerm A B (Matrix.diagonal fun i : Fin m => if h : i.val < l then x ⟨i.val, h⟩ else 0) k =
      pfqTerm A B (Matrix.diagonal x) k := by
  sorry

/-- In rank one the normalized Bessel function is the ordinary Bessel power series. A lower
parameter in `{0, -1, -2, …}` gives zero denominators on both sides. -/
theorem besselJ_scalar (b : ℂ) (x : ℝ) :
    HasSum (fun k : ℕ => (-(x : ℂ)) ^ k / (k.factorial * ∏ j ∈ Finset.range k, (b + j)))
      (besselJ b (Matrix.diagonal fun _ : Fin 1 => x)) := by
  sorry

end SFMAT
