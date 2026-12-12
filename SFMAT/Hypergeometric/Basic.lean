module

public import SFMAT.Zonal.Basic

/-!
# Hypergeometric functions of one and two matrix arguments

The hypergeometric series of matrix argument are sums of zonal polynomials, grouped by total
weight. The total sums are meaningful in their domains of convergence; outside them `∑'` gives
the junk value `0`, so convergence statements are separate results.

## Main definitions

* `SFMAT.pfqTerm A B X k = ∑_{|κ| = k} [A]κ / [B]κ * Cκ(X) / k!`: the homogeneous term of weight
  `k` of `pFq(A; B; X)`, with upper parameters `A` and lower parameters `B`.
* `SFMAT.pfqTerm₂ A B X Y k`: the corresponding term of the two-argument series, with
  `Cκ(X) Cκ(Y) / Cκ(1)`.
* `SFMAT.pfq A B X` and `SFMAT.pfq₂ A B X Y`: the sums over all weights.
* `SFMAT.kummer a c X = ₁F₁(a; c; X)` and `SFMAT.besselJ b X = ₀F₁(b; -X)`: Kummer's function
  and the normalized Bessel function of Herz.

## Main results

* `SFMAT.pfqTerm_zero`, `SFMAT.pfqTerm_one`: the constant and the linear term.
* `SFMAT.pfq_zero_right`: every series equals one at the zero matrix.
* `SFMAT.pfq_perm`, `SFMAT.pfq_cons_cons`: invariance under permutation of the parameters, and
  cancellation of an admissible common parameter.
* `SFMAT.GammaConvergent.lowerAdmissible`: a lower parameter in the gamma half-plane is
  admissible.

## References

* DLMF §35.8 for the series, §35.6 for Kummer's function.
* Herz, *Bessel functions of matrix argument*, for the normalization of `besselJ`.
-/

public noncomputable section

namespace SFMAT

open Finset

variable {m : ℕ}

/-- The homogeneous term of weight `k` of `pFq(A; B; X)` in the real case `θ = 1 / 2`. -/
def pfqTerm (A B : List ℂ) (X : Mat m) (k : ℕ) : ℂ :=
  ∑ κ ∈ partitions m k, hypergeometricCoeff (1 / 2) A B κ * zonal κ X / k.factorial

/-- The defining formula of `pfqTerm`. -/
theorem pfqTerm_def (A B : List ℂ) (X : Mat m) (k : ℕ) :
    pfqTerm A B X k =
      ∑ κ ∈ partitions m k, hypergeometricCoeff (1 / 2) A B κ * zonal κ X / k.factorial := (rfl)

/-- The homogeneous term of weight `k` of the two-argument series, in which each pair of zonal
polynomials is divided by the value at the identity. -/
def pfqTerm₂ (A B : List ℂ) (X Y : Mat m) (k : ℕ) : ℂ :=
  ∑ κ ∈ partitions m k, hypergeometricCoeff (1 / 2) A B κ * zonal κ X * zonal κ Y /
    (k.factorial * zonalMass κ)

/-- The defining formula of `pfqTerm₂`. -/
theorem pfqTerm₂_def (A B : List ℂ) (X Y : Mat m) (k : ℕ) :
    pfqTerm₂ A B X Y k =
      ∑ κ ∈ partitions m k, hypergeometricCoeff (1 / 2) A B κ * zonal κ X * zonal κ Y /
        (k.factorial * zonalMass κ) := (rfl)

/-- The hypergeometric function `pFq(A; B; X)` of one real symmetric matrix argument, summed by
weight (DLMF §35.8). -/
def pfq (A B : List ℂ) (X : Mat m) : ℂ := ∑' k, pfqTerm A B X k

/-- The defining formula of `pfq`. -/
theorem pfq_def (A B : List ℂ) (X : Mat m) : pfq A B X = ∑' k, pfqTerm A B X k := (rfl)

/-- The hypergeometric function of two real symmetric matrix arguments, summed by weight. -/
def pfq₂ (A B : List ℂ) (X Y : Mat m) : ℂ := ∑' k, pfqTerm₂ A B X Y k

/-- The defining formula of `pfq₂`. -/
theorem pfq₂_def (A B : List ℂ) (X Y : Mat m) : pfq₂ A B X Y = ∑' k, pfqTerm₂ A B X Y k := (rfl)

/-- Kummer's confluent hypergeometric function `₁F₁(a; c; X)` (DLMF §35.6). -/
def kummer (a c : ℂ) (X : Mat m) : ℂ := pfq [a] [c] X

/-- The defining formula of `kummer`. -/
theorem kummer_def (a c : ℂ) (X : Mat m) : kummer a c X = pfq [a] [c] X := (rfl)

/-- The normalized Bessel function `₀F₁(b; -X)` of Herz, with value one at the zero matrix. -/
def besselJ (b : ℂ) (X : Mat m) : ℂ := pfq [] [b] (-X)

/-- The defining formula of `besselJ`. -/
theorem besselJ_def (b : ℂ) (X : Mat m) : besselJ b X = pfq [] [b] (-X) := (rfl)

/-- Each homogeneous term of the two-argument series is symmetric in the arguments. -/
theorem pfqTerm₂_comm (A B : List ℂ) (X Y : Mat m) (k : ℕ) :
    pfqTerm₂ A B X Y k = pfqTerm₂ A B Y X k := by
  simp only [pfqTerm₂_def, mul_right_comm (hypergeometricCoeff _ _ _ _) (zonal _ X)]

/-- The two-argument series is symmetric in the arguments. -/
theorem pfq₂_comm (A B : List ℂ) (X Y : Mat m) : pfq₂ A B X Y = pfq₂ A B Y X := by
  rw [pfq₂_def, pfq₂_def, funext (pfqTerm₂_comm A B X Y)]

/-- The constant term of every series is one. -/
@[simp] theorem pfqTerm_zero (A B : List ℂ) (X : Mat m) : pfqTerm A B X 0 = 1 := by
  simp [pfqTerm_def, partitions_zero]

/-- At the zero matrix every homogeneous term of positive weight vanishes. -/
theorem pfqTerm_zero_right (A B : List ℂ) {k : ℕ} (hk : k ≠ 0) :
    pfqTerm A B (0 : Mat m) k = 0 := by
  refine sum_eq_zero fun κ hκ => ?_
  have hκ0 : κ ≠ 0 := by
    rintro rfl
    exact hk ((mem_partitions.mp hκ).2.symm.trans (by simp))
  rw [zonal_zero_right hκ0, mul_zero, zero_div]

/-- Every hypergeometric series equals one at the zero matrix, for all parameters. -/
@[simp] theorem pfq_zero_right (A B : List ℂ) : pfq A B (0 : Mat m) = 1 := by
  rw [pfq_def, tsum_eq_single 0 fun k hk => pfqTerm_zero_right A B hk, pfqTerm_zero]

/-- The normalized Bessel function equals one at the zero matrix, for every parameter. -/
@[simp] theorem besselJ_zero (b : ℂ) : besselJ b (0 : Mat m) = 1 := by
  rw [besselJ_def, neg_zero, pfq_zero_right]

/-- The linear term is `∏ A / ∏ B * tr X`. -/
theorem pfqTerm_one [NeZero m] (A B : List ℂ) (X : Mat m) :
    pfqTerm A B X 1 = A.prod / B.prod * X.trace := by
  rw [pfqTerm_def, partitions_one, sum_singleton, hypergeometricCoeff_single, zonal_single,
    Nat.factorial_one, Nat.cast_one, div_one]

/-- The homogeneous terms depend only on the multisets of parameters. -/
theorem pfqTerm_perm {A A' B B' : List ℂ} (hA : A.Perm A') (hB : B.Perm B') (X : Mat m) (k : ℕ) :
    pfqTerm A B X k = pfqTerm A' B' X k := by
  simp only [pfqTerm_def, hypergeometricCoeff_perm _ hA hB]

/-- The hypergeometric series depends only on the multisets of parameters. -/
theorem pfq_perm {A A' B B' : List ℂ} (hA : A.Perm A') (hB : B.Perm B') (X : Mat m) :
    pfq A B X = pfq A' B' X := by
  rw [pfq_def, pfq_def, funext (pfqTerm_perm hA hB X)]

/-- An admissible parameter common to both lists cancels. -/
theorem pfq_cons_cons {c : ℂ} (A B : List ℂ) (hc : LowerAdmissible m (1 / 2) [c]) (X : Mat m) :
    pfq (c :: A) (c :: B) X = pfq A B X := by
  simp only [pfq_def, pfqTerm_def, hypergeometricCoeff_cons_cons A B hc]

/-- A lower parameter in the gamma half-plane is admissible: `b - i / 2 + j` has positive real
part for every row `i < m`. -/
theorem GammaConvergent.lowerAdmissible {b : ℂ} (hb : GammaConvergent m b) :
    LowerAdmissible m (1 / 2) [b] := by
  rw [lowerAdmissible_iff]
  intro c hc i j h
  rw [List.mem_singleton] at hc
  subst hc
  rw [gammaConvergent_iff] at hb
  have hi : (i.val : ℝ) + 1 ≤ m := by exact_mod_cast i.isLt
  have hre := congrArg Complex.re h
  simp only [Complex.add_re, Complex.sub_re, Complex.mul_re, Complex.natCast_re,
    Complex.natCast_im, Complex.zero_re, mul_zero, sub_zero] at hre
  norm_num at hre
  linarith [(Nat.cast_nonneg j : (0 : ℝ) ≤ j)]

end SFMAT
