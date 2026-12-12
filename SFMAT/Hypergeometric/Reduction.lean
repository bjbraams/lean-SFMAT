module

public import SFMAT.Basic.Series

/-!
# Rank reduction and first-kind Bessel series

Zero padding and the scalar Bessel normalization (DLMF §§35.5 and 35.7).
-/

public noncomputable section

namespace SFMAT

/-- Padding a diagonal argument by zeros leaves every homogeneous term unchanged,
even for a formal series outside its convergence region. -/
theorem term_pad_zero {m l : ℕ} [NeZero l] (hl : l ≤ m) (x : Fin l → ℝ)
    (A : List ℂ) {B : List ℂ} (hb : Regular m (1 / 2) B) (k : ℕ) :
    term A B (Matrix.diagonal fun i : Fin m => if h : i.val < l then x ⟨i.val, h⟩ else 0) k =
      term A B (Matrix.diagonal x) k := by
  sorry

/-- In rank one the normalized Bessel function has the ordinary Bessel power series. -/
theorem besselJ_scalar {b : ℂ} (hb : Regular 1 (1 / 2) [b]) (x : ℝ) :
    HasSum (fun k : ℕ => (-(x : ℂ)) ^ k /
      (k.factorial * ∏ j ∈ Finset.range k, (b + j)))
      (besselJ b (Matrix.diagonal fun _ : Fin 1 => x)) := by
  sorry

end SFMAT
