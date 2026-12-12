module

public import SFMAT.Hypergeometric.Basic
public import SFMAT.Basic.Vandermonde

/-!
# The complex Hermitian specialization

The complex Hermitian case has Jack parameter one, where zonal polynomials are Schur functions.

## Main definitions

* `SFMAT.hookProduct κ`: the product of the hook lengths of `κ`.
* `SFMAT.schurQuotient κ x = det (x i ^ (κ j + m - 1 - j)) / Δ(x)`: the Schur function as a
  quotient of alternants, on a simple spectrum.
* `SFMAT.unitaryTerm A B x k = ∑_{|κ| = k} [A]κ / [B]κ sκ(x) / Hκ`: the weight `k` term of the
  hypergeometric series of Hermitian argument, with Pochhammer symbols at `θ = 1`.
* `SFMAT.shiftedScalarPfq A B j t`: the scalar series with every parameter lowered by `j`.

## Main results

* `SFMAT.jackHookProduct_one`: at Jack parameter one the two hook products coincide.

## References

* Gross and Richards, *Special functions of matrix argument I*.
-/

public noncomputable section

namespace SFMAT

open Finset Matrix

variable {m : ℕ}

/-- The product of the hook lengths `a + l + 1` over the boxes of `κ`, with arm length `a` and
leg length `l`. -/
def hookProduct (κ : Fin m → ℕ) : ℕ :=
  ∏ i, ∏ j ∈ range (κ i), (κ i - (j + 1) + (univ.filter fun t => i < t ∧ j < κ t).card + 1)

/-- The defining formula of `hookProduct`. -/
theorem hookProduct_def (κ : Fin m → ℕ) :
    hookProduct κ =
      ∏ i, ∏ j ∈ range (κ i), (κ i - (j + 1) + (univ.filter fun t => i < t ∧ j < κ t).card + 1) :=
  (rfl)

/-- At Jack parameter one the upper and lower hook products are both the hook product. -/
theorem jackHookProduct_one (κ : Fin m → ℕ) : jackHookProduct 1 κ = (hookProduct κ : ℂ) ^ 2 := by
  rw [jackHookProduct_def, hookProduct_def, Nat.cast_prod, ← prod_pow]
  refine prod_congr rfl fun i _ => ?_
  rw [Nat.cast_prod, ← prod_pow]
  refine prod_congr rfl fun j _ => ?_
  push_cast
  ring

/-- The Schur function of `κ` as the quotient of the alternant with exponents `κ j + m - 1 - j`
by the Vandermonde product; it is meaningful on a simple spectrum. -/
def schurQuotient (κ : Fin m → ℕ) (x : Fin m → ℝ) : ℂ :=
  (Matrix.of fun i j => (x i : ℂ) ^ (κ j + (m - 1 - j.val))).det / vandermonde x

/-- The defining formula of `schurQuotient`. -/
theorem schurQuotient_def (κ : Fin m → ℕ) (x : Fin m → ℝ) :
    schurQuotient κ x =
      (Matrix.of fun i j => (x i : ℂ) ^ (κ j + (m - 1 - j.val))).det / vandermonde x := (rfl)

/-- The weight `k` term of the hypergeometric series of Hermitian argument on a simple spectrum,
`∑_{|κ| = k} [A]κ / [B]κ sκ(x) / Hκ` with Pochhammer symbols at `θ = 1`. -/
def unitaryTerm (A B : List ℂ) (x : Fin m → ℝ) (k : ℕ) : ℂ :=
  ∑ κ ∈ partitions m k, hypergeometricCoeff 1 A B κ * schurQuotient κ x / hookProduct κ

/-- The defining formula of `unitaryTerm`. -/
theorem unitaryTerm_def (A B : List ℂ) (x : Fin m → ℝ) (k : ℕ) :
    unitaryTerm A B x k =
      ∑ κ ∈ partitions m k, hypergeometricCoeff 1 A B κ * schurQuotient κ x / hookProduct κ :=
  (rfl)

/-- The scalar hypergeometric series at `t` with every parameter lowered by `j`, evaluated as
the rank one matrix series. -/
def shiftedScalarPfq (A B : List ℂ) (j : ℕ) (t : ℝ) : ℂ :=
  pfq (A.map fun a => a - j) (B.map fun b => b - j) (diagonal fun _ : Fin 1 => t)

/-- The defining formula of `shiftedScalarPfq`. -/
theorem shiftedScalarPfq_def (A B : List ℂ) (j : ℕ) (t : ℝ) :
    shiftedScalarPfq A B j t =
      pfq (A.map fun a => a - j) (B.map fun b => b - j) (diagonal fun _ : Fin 1 => t) := (rfl)

end SFMAT
