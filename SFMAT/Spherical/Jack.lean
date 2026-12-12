module

public import SFMAT.Basic.Zonal
public import SFMAT.Basic.Radial

/-!
# Jack eigenoperator and branching at parameter two

The eigenvalue and interlacing law are independent of scalar normalization
(Stanley, Some combinatorial properties of Jack symmetric functions).
-/

public noncomputable section

namespace SFMAT

variable {m k : ℕ} [NeZero m]

/-- At a simple spectrum the real zonal polynomial is a Jack eigenfunction. -/
theorem zonal_eigen {κ : Fin m → ℕ} (hk : κ ∈ shapes m k) (x : Fin m → ℝ)
    (hd : Function.Injective x) :
    let f := fun y : Fin m → ℝ => zonal κ (Matrix.diagonal y)
    (∑ i, ((x i : ℂ) ^ 2 * radialD (radialD f i) i x +
      ∑ j ∈ Finset.univ.erase i, (x i : ℂ) ^ 2 / ((x i : ℂ) - x j) * radialD f i x)) =
      (∑ i, (κ i : ℂ) * ((κ i : ℂ) - 1 + ((m : ℂ) - i.val - 1))) * f x := by
  sorry

/-- Restricting one spectral coordinate gives an expansion on interlacing shapes
whose coefficients are independent of all the spectral variables. -/
theorem zonal_branch {κ : Fin (m + 1) → ℕ} (hk : κ ∈ shapes (m + 1) k) :
    ∃ c : (Fin m → ℕ) → ℂ, ∀ (x : Fin m → ℝ) (t : ℝ),
      zonal κ (Matrix.diagonal (Fin.snoc x t)) =
        ∑ j ∈ Finset.range (k + 1), ∑ μ ∈ shapes m j,
          if ∀ i : Fin m, κ i.castSucc ≥ μ i ∧ μ i ≥ κ i.succ then
            c μ * zonal μ (Matrix.diagonal x) * (t : ℂ) ^ (k - j) else 0 := by
  sorry

end SFMAT
