module

public import SFMAT.Zonal.Basic
public import SFMAT.Basic.Radial

/-!
# The Jack eigenoperator and branching at parameter two

## Main results

* `SFMAT.zonal_diagonal_eigen`: on a simple spectrum the zonal polynomial is an eigenfunction of
  the Laplace–Beltrami operator of the cone, written in the eigenvalues.
* `SFMAT.exists_zonal_branching`: fixing the last eigenvalue expands a zonal polynomial over the
  partitions interlacing with `κ`.

Both statements are independent of the scalar normalization of the zonal polynomials.

## References

* Stanley, *Some combinatorial properties of Jack symmetric functions*.
* Muirhead, *Aspects of Multivariate Statistical Theory*, Chapter 7.
-/

public noncomputable section

namespace SFMAT

variable {m k : ℕ}

/-- On a simple spectrum the zonal polynomial is an eigenfunction of
`∑ᵢ xᵢ² ∂ᵢ² + ∑_{i ≠ j} xᵢ² / (xᵢ - xⱼ) ∂ᵢ`, with eigenvalue
`∑ᵢ κᵢ (κᵢ - 1 + m - i - 1)`. -/
theorem zonal_diagonal_eigen {κ : Fin m → ℕ} (hκ : Antitone κ) (x : Fin m → ℝ)
    (hd : Function.Injective x) :
    (∑ i, ((x i : ℂ) ^ 2 *
        radialDeriv (radialDeriv (fun y => zonal κ (Matrix.diagonal y)) i) i x +
      ∑ j ∈ Finset.univ.erase i, (x i : ℂ) ^ 2 / ((x i : ℂ) - x j) *
        radialDeriv (fun y => zonal κ (Matrix.diagonal y)) i x)) =
      (∑ i, (κ i : ℂ) * ((κ i : ℂ) - 1 + ((m : ℂ) - i.val - 1))) * zonal κ (Matrix.diagonal x) := by
  sorry

/-- Restricting the last spectral coordinate expands a zonal polynomial over the partitions
interlacing with `κ`, with coefficients independent of the spectral variables. -/
theorem exists_zonal_branching {κ : Fin (m + 1) → ℕ} (hk : κ ∈ partitions (m + 1) k) :
    ∃ c : (Fin m → ℕ) → ℂ, ∀ (x : Fin m → ℝ) (t : ℝ),
      zonal κ (Matrix.diagonal (Fin.snoc x t)) =
        ∑ j ∈ Finset.range (k + 1), ∑ μ ∈ partitions m j,
          if ∀ i : Fin m, κ i.castSucc ≥ μ i ∧ μ i ≥ κ i.succ then
            c μ * zonal μ (Matrix.diagonal x) * (t : ℂ) ^ (k - j) else 0 := by
  sorry

end SFMAT
