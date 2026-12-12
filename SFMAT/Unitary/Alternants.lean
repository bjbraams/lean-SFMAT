module

public import SFMAT.Unitary.Basic

/-!
# Schur functions and hypergeometric alternants

## Main results

* `SFMAT.exists_continuous_schurQuotient_one`: the Schur quotient extends continuously to the
  identity, with value `[m]κ / Hκ` (Pochhammer symbol at `θ = 1`).
* `SFMAT.hasSum_unitaryTerm`: the Gross–Richards formula, the hypergeometric series of Hermitian
  argument as a quotient of a determinant of scalar series by the Vandermonde product.

## References

* Gross and Richards, *Special functions of matrix argument I*.
-/

public noncomputable section

namespace SFMAT

open Matrix

variable {m : ℕ}

/-- The Schur quotient extends continuously from simple spectra to the identity, where it takes
the hook-content value. -/
theorem exists_continuous_schurQuotient_one {k : ℕ} {κ : Fin m → ℕ} (hk : κ ∈ partitions m k) :
    ∃ f : (Fin m → ℝ) → ℂ, Continuous f ∧
      (∀ x, Function.Injective x → f x = schurQuotient κ x) ∧
      f 1 = partitionPochhammer 1 m κ / hookProduct κ := by
  sorry

/-- The Gross–Richards determinant formula on a simple spectrum in the convergence region. -/
theorem hasSum_unitaryTerm {A B : List ℂ} (x : Fin m → ℝ) (hb : LowerAdmissible m 1 B)
    (hx : Function.Injective x) (hp : A.length ≤ B.length ∨
      A.length = B.length + 1 ∧ ∀ i, |x i| < 1) :
    HasSum (unitaryTerm A B x)
      ((Matrix.of fun i j : Fin m =>
        (x i : ℂ) ^ (m - 1 - j.val) * shiftedScalarPfq A B j.val (x i)).det / vandermonde x) := by
  sorry

end SFMAT
