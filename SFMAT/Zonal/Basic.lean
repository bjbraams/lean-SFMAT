module

public import SFMAT.Basic.Orthogonal
public import SFMAT.Basic.Parameters
public import SFMAT.Basic.Powers

/-!
# Spherical and zonal polynomials

The spherical polynomial of a partition is the orthogonal average of its principal power; the
zonal polynomial is the same function in the trace normalization, where the zonal polynomials of
weight `k` add up to `(tr X) ^ k`. The translation coefficients of spherical polynomials are
defined at the end.

## Main definitions

* `SFMAT.spherical κ X = ∫ principalPower κ (U X Uᵀ) dU`: the spherical polynomial, normalized by
  the value one at the identity.
* `SFMAT.jackHookProduct α κ`: the product of the upper and lower hook lengths of the Jack
  symmetric function with parameter `α`.
* `SFMAT.zonalMass κ`: the value at the identity of the zonal polynomial in trace normalization.
* `SFMAT.zonal κ = zonalMass κ * spherical κ`: the zonal polynomial `Cκ`.
* `SFMAT.subpartitions κ`, `SFMAT.sphericalSum κ c` and `SFMAT.binomial κ`: the partitions in
  the diagram of `κ`, finite spherical expansions over them, and the coordinates of
  `X ↦ spherical κ (1 + X)` in such an expansion.

## Main results

* `SFMAT.spherical_one`, `SFMAT.zonal_one`: the values at the identity.
* `SFMAT.spherical_zero`, `SFMAT.zonal_zero`: the empty diagram gives the constant one.
* `SFMAT.spherical_zero_right`, `SFMAT.zonal_zero_right`: a nonempty diagram vanishes at the
  zero matrix.
* `SFMAT.spherical_single`, `SFMAT.zonal_single`: the single box gives `tr X / m` and `tr X`.

## References

* DLMF §35.4. The definition by an orthogonal average follows Bastiaan J Braams,
  `lean-DLMF/DLMF/MatrixArgument/Basic.lean` (see `CREDITS.md`). The value at the identity uses
  the two hook products of Jack symmetric functions at parameter two (Stanley, *Some
  combinatorial properties of Jack symmetric functions*).
* Faraut and Korányi, *Analysis on Symmetric Cones*, Chapter XI, for the translation
  coefficients.
-/

public noncomputable section

namespace SFMAT

open MeasureTheory Matrix Finset

variable {m : ℕ}

/-- The spherical polynomial of a partition: the Haar average of its principal power over the
orthogonal orbit (DLMF §35.4). -/
def spherical (κ : Fin m → ℕ) (X : Mat m) : ℂ :=
  ∫ U, (principalPower κ ((U : Mat m) * X * (U : Mat m)ᵀ) : ℂ) ∂orthogonalHaar m

/-- The defining formula of `spherical`. -/
theorem spherical_def (κ : Fin m → ℕ) (X : Mat m) :
    spherical κ X =
      ∫ U, (principalPower κ ((U : Mat m) * X * (U : Mat m)ᵀ) : ℂ) ∂orthogonalHaar m := (rfl)

/-- The empty diagram has spherical polynomial one. -/
@[simp] theorem spherical_zero (X : Mat m) : spherical (0 : Fin m → ℕ) X = 1 := by
  simp [spherical_def]

/-- Every spherical polynomial equals one at the identity. -/
@[simp] theorem spherical_one (κ : Fin m → ℕ) : spherical κ (1 : Mat m) = 1 := by
  simp [spherical_def, orthogonal_mul_transpose]

/-- A nonempty diagram has spherical polynomial zero at the zero matrix. -/
theorem spherical_zero_right {κ : Fin m → ℕ} (hκ : κ ≠ 0) : spherical κ (0 : Mat m) = 0 := by
  simp [spherical_def, principalPower_zero_right hκ]

/-- The single box gives the spherical polynomial `tr X / m`. -/
theorem spherical_single [NeZero m] (X : Mat m) :
    spherical (Pi.single 0 1) X = (X.trace : ℂ) / m := by
  simp_rw [spherical_def, principalPower_single]
  exact integral_orthogonal_conj_apply_self_eq X 0

/-- The product of the two Jack hook factors `(α a + l + 1) (α (a + 1) + l)` over the boxes of a
partition, with arm length `a` and leg length `l`. -/
def jackHookProduct (α : ℂ) (κ : Fin m → ℕ) : ℂ :=
  ∏ i, ∏ j ∈ range (κ i),
    let arm : ℂ := ↑(κ i - (j + 1))
    let leg : ℂ := ↑(univ.filter fun t => i < t ∧ j < κ t).card
    (α * arm + leg + 1) * (α * (arm + 1) + leg)

/-- The defining formula of `jackHookProduct`: the arm and leg lengths count the boxes strictly
to the right of and strictly below a box. -/
theorem jackHookProduct_def (α : ℂ) (κ : Fin m → ℕ) :
    jackHookProduct α κ =
      ∏ i, ∏ j ∈ range (κ i),
        let arm : ℂ := ↑(κ i - (j + 1))
        let leg : ℂ := ↑(univ.filter fun t => i < t ∧ j < κ t).card
        (α * arm + leg + 1) * (α * (arm + 1) + leg) := (rfl)

/-- The empty diagram has hook product one. -/
@[simp] theorem jackHookProduct_zero (α : ℂ) : jackHookProduct α (0 : Fin m → ℕ) = 1 := by
  simp [jackHookProduct_def]

/-- The single box has hook product `α`. -/
theorem jackHookProduct_single [NeZero m] (α : ℂ) :
    jackHookProduct α (Pi.single 0 1 : Fin m → ℕ) = α := by
  rw [jackHookProduct_def, prod_eq_single_of_mem 0 (mem_univ 0) fun i _ hi => by
    rw [Pi.single_eq_of_ne hi, prod_range_zero]]
  have hleg :
      (univ.filter fun t : Fin m => 0 < t ∧ 0 < (Pi.single 0 1 : Fin m → ℕ) t).card = 0 := by
    rw [card_eq_zero, filter_eq_empty_iff]
    intro t _ ht
    rw [Pi.single_eq_of_ne (ne_of_gt ht.1)] at ht
    exact Nat.lt_irrefl 0 ht.2
  simp [hleg]

/-- The value at the identity of the zonal polynomial of `κ` in trace normalization,
`4 ^ k k! [m / 2]κ / (upper and lower hook products at α = 2)` for `κ` of weight `k`. -/
def zonalMass (κ : Fin m → ℕ) : ℂ :=
  4 ^ (∑ i, κ i) * (∑ i, κ i).factorial * partitionPochhammer (1 / 2) (m / 2 : ℂ) κ /
    jackHookProduct 2 κ

/-- The defining formula of `zonalMass`. -/
theorem zonalMass_def (κ : Fin m → ℕ) :
    zonalMass κ = 4 ^ (∑ i, κ i) * (∑ i, κ i).factorial *
      partitionPochhammer (1 / 2) (m / 2 : ℂ) κ / jackHookProduct 2 κ := (rfl)

/-- The empty diagram has trace normalization one. -/
@[simp] theorem zonalMass_zero : zonalMass (0 : Fin m → ℕ) = 1 := by
  simp [zonalMass_def]

/-- The single box has trace normalization `m`. -/
theorem zonalMass_single [NeZero m] : zonalMass (Pi.single 0 1 : Fin m → ℕ) = m := by
  rw [zonalMass_def, jackHookProduct_single, partitionPochhammer_single, sum_pi_single']
  simp only [mem_univ, ite_true, Nat.factorial_one, pow_one, Nat.cast_one, mul_one]
  ring

/-- The zonal polynomial `Cκ`, the spherical polynomial in trace normalization (DLMF §35.4). -/
def zonal (κ : Fin m → ℕ) (X : Mat m) : ℂ := zonalMass κ * spherical κ X

/-- The defining formula of `zonal`. -/
theorem zonal_def (κ : Fin m → ℕ) (X : Mat m) : zonal κ X = zonalMass κ * spherical κ X := (rfl)

/-- The empty diagram has zonal polynomial one. -/
@[simp] theorem zonal_zero (X : Mat m) : zonal (0 : Fin m → ℕ) X = 1 := by
  simp [zonal_def]

/-- At the identity the zonal polynomial takes the value `zonalMass κ`. -/
@[simp] theorem zonal_one (κ : Fin m → ℕ) : zonal κ (1 : Mat m) = zonalMass κ := by
  simp [zonal_def]

/-- A nonempty diagram has zonal polynomial zero at the zero matrix. -/
theorem zonal_zero_right {κ : Fin m → ℕ} (hκ : κ ≠ 0) : zonal κ (0 : Mat m) = 0 := by
  rw [zonal_def, spherical_zero_right hκ, mul_zero]

/-- The single box has zonal polynomial `tr X`. -/
theorem zonal_single [NeZero m] (X : Mat m) : zonal (Pi.single 0 1) X = X.trace := by
  rw [zonal_def, zonalMass_single, spherical_single,
    mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr (NeZero.ne m))]

/-! ### Translation coefficients -/

/-- The partitions contained in the diagram of `κ`, including the empty diagram. -/
def subpartitions (κ : Fin m → ℕ) : Finset (Fin m → ℕ) :=
  (Fintype.piFinset fun i => range (κ i + 1)).filter fun μ => ∀ i j : Fin m, i ≤ j → μ j ≤ μ i

/-- The defining formula of `subpartitions`. -/
theorem subpartitions_def (κ : Fin m → ℕ) :
    subpartitions κ =
      (Fintype.piFinset fun i => range (κ i + 1)).filter fun μ =>
        ∀ i j : Fin m, i ≤ j → μ j ≤ μ i := (rfl)

/-- The finite spherical expansion `∑ μ ⊆ κ, c μ * spherical μ X` on the symmetric subspace. -/
def sphericalSum (κ : Fin m → ℕ) (c : ↥(subpartitions κ) → ℂ) (X : SymMatrix m) : ℂ :=
  ∑ μ : ↥(subpartitions κ), c μ * spherical μ.val X

/-- The defining formula of `sphericalSum`. -/
theorem sphericalSum_def (κ : Fin m → ℕ) (c : ↥(subpartitions κ) → ℂ) (X : SymMatrix m) :
    sphericalSum κ c X = ∑ μ : ↥(subpartitions κ), c μ * spherical μ.val X := (rfl)

/-- The generalized binomial coefficients of `κ`: the coordinates of the translate
`X ↦ spherical κ (1 + X)` in the expansion `sphericalSum κ`. They are the coefficients of an
actual expansion once that expansion is known to exist (`SFMAT.sphericalSum_binomial`). -/
def binomial (κ : Fin m → ℕ) : ↥(subpartitions κ) → ℂ :=
  Function.invFun (sphericalSum κ) (fun X : SymMatrix m => spherical κ (1 + (X : Mat m)))

/-- The defining formula of `binomial`. -/
theorem binomial_def (κ : Fin m → ℕ) :
    binomial κ =
      Function.invFun (sphericalSum κ) (fun X : SymMatrix m => spherical κ (1 + (X : Mat m))) :=
  (rfl)

end SFMAT
