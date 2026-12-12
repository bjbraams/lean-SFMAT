module

public import SFMAT.Basic.Zonal
public import Mathlib.RingTheory.MvPolynomial.Homogeneous

/-!
# Spherical basis on diagonal matrices

Orthogonal invariance reduces the homogeneous basis theorem to symmetric
polynomials on a diagonal section (Faraut and Korányi, Chapter XI).
-/

public noncomputable section

namespace SFMAT

variable {m : ℕ} [NeZero m]

/-- Every spherical polynomial restricts to a symmetric homogeneous polynomial
of degree equal to the weight. -/
theorem spherical_polynomial {k : ℕ} {κ : Fin m → ℕ} (hk : κ ∈ shapes m k) :
    ∃ p : MvPolynomial (Fin m) ℂ, p.IsSymmetric ∧ p.IsHomogeneous k ∧
      ∀ x : Fin m → ℝ, spherical κ (Matrix.diagonal x) =
        MvPolynomial.eval (fun i => (x i : ℂ)) p := by
  sorry

/-- Symmetric homogeneous polynomials have unique spherical coordinates. -/
theorem spherical_basis (k : ℕ) (p : MvPolynomial (Fin m) ℂ)
    (hs : p.IsSymmetric) (hh : p.IsHomogeneous k) :
    ∃! c : ↥(shapes m k) → ℂ, ∀ x : Fin m → ℝ,
      MvPolynomial.eval (fun i => (x i : ℂ)) p =
        ∑ κ : ↥(shapes m k), c κ * spherical κ.val (Matrix.diagonal x) := by
  sorry

end SFMAT
