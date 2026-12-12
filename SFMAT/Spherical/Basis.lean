module

public import SFMAT.Zonal.Basic
public import Mathlib.RingTheory.MvPolynomial.Symmetric.Defs
public import Mathlib.RingTheory.MvPolynomial.Homogeneous

/-!
# The spherical basis on diagonal matrices

Orthogonal invariance reduces the basis theorem for invariant homogeneous polynomials to
symmetric polynomials of the diagonal entries.

## Main results

* `SFMAT.exists_isSymmetric_spherical_diagonal`: on diagonal matrices a spherical polynomial of
  weight `k` is a symmetric homogeneous polynomial of degree `k`.
* `SFMAT.existsUnique_spherical_coeffs`: the spherical polynomials of weight `k` form a basis of
  the symmetric homogeneous polynomials of degree `k`.

## References

* Faraut and Korányi, *Analysis on Symmetric Cones*, Chapter XI.
-/

public noncomputable section

namespace SFMAT

variable {m : ℕ}

/-- On diagonal matrices every spherical polynomial is a symmetric homogeneous polynomial of
degree equal to the weight. -/
theorem exists_isSymmetric_spherical_diagonal {k : ℕ} {κ : Fin m → ℕ} (hk : κ ∈ partitions m k) :
    ∃ p : MvPolynomial (Fin m) ℂ, p.IsSymmetric ∧ p.IsHomogeneous k ∧
      ∀ x : Fin m → ℝ, spherical κ (Matrix.diagonal x) =
        MvPolynomial.eval (fun i => (x i : ℂ)) p := by
  sorry

/-- A symmetric homogeneous polynomial of degree `k` has unique coordinates in the spherical
polynomials of weight `k`. -/
theorem existsUnique_spherical_coeffs (k : ℕ) (p : MvPolynomial (Fin m) ℂ)
    (hs : p.IsSymmetric) (hh : p.IsHomogeneous k) :
    ∃! c : ↥(partitions m k) → ℂ, ∀ x : Fin m → ℝ,
      MvPolynomial.eval (fun i => (x i : ℂ)) p =
        ∑ κ : ↥(partitions m k), c κ * spherical κ.val (Matrix.diagonal x) := by
  sorry

end SFMAT
