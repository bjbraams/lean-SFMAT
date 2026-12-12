module

public import SFMAT.Basic.Series
public import SFMAT.Basic.Radial
public import SFMAT.Basic.SecondKind
import SFMAT.Hypergeometric.Expansions
import SFMAT.Spherical.Factorials
import Mathlib.Algebra.BigOperators.GroupWithZero.Finset

/-!
# Differential system and K-Bessel transforms

The normalized first kind and the second-kind integral use the conventions of
Herz, Bessel functions of matrix argument.
-/

public noncomputable section

namespace SFMAT

open Finset Matrix

variable {m : ℕ} [NeZero m] {b s ν : ℂ} {X Y : Mat m}

omit [NeZero m] in
/-- A positive-weight diagram has zonal polynomial zero at the zero matrix. -/
theorem zonal_matrix_zero {k : ℕ} (hk : k ≠ 0) {κ : Fin m → ℕ} (hκ : κ ∈ shapes m k) :
    zonal κ (0 : Mat m) = 0 := by
  rw [shapes_def, mem_filter] at hκ
  rcases hκ with ⟨-, -, hsum⟩
  have hpos : ∃ i, 0 < κ i := by
    by_contra h
    push Not at h
    have : ∑ i, κ i = 0 := sum_eq_zero fun i _ => Nat.eq_zero_of_le_zero (h i)
    omega
  obtain ⟨i, hi⟩ := hpos
  let s := univ.filter fun t : Fin m => 0 < κ t
  have hsne : s.Nonempty := ⟨i, mem_filter.mpr ⟨mem_univ _, hi⟩⟩
  let j := s.max' hsne
  have hj : 0 < κ j := (mem_filter.mp (max'_mem s hsne)).2
  have htail (t : Fin m) (ht : j < t) : κ t = 0 := by
    by_contra hne
    exact lt_irrefl j (ht.trans_le (le_max' s t
      (mem_filter.mpr ⟨mem_univ _, Nat.pos_of_ne_zero hne⟩)))
  have hexp : κ j - (if h : j.val + 1 < m then κ ⟨j.val + 1, h⟩ else 0) ≠ 0 := by
    by_cases h : j.val + 1 < m
    · have hlt : j < ⟨j.val + 1, h⟩ := Nat.lt_succ_self _
      simp only [h, htail _ hlt]
      exact ne_of_gt hj
    · simp only [h]
      exact ne_of_gt hj
  have hdet : minor (0 : Mat m) j = 0 := by
    have : Nonempty (Fin (j.val + 1)) := ⟨0⟩
    rw [minor_def]
    have hsub : ((0 : Mat m).submatrix (Fin.castLE j.isLt) (Fin.castLE j.isLt)) = 0 := by
      ext a b
      simp [submatrix_apply]
    rw [hsub, det_zero]
  have hpp : principalPower κ (0 : Mat m) = 0 := by
    rw [principalPower_def]
    exact prod_eq_zero (mem_univ j) (by rw [hdet, zero_pow hexp])
  rw [zonal_def, spherical_def]
  simp_rw [mul_zero, zero_mul, hpp, Complex.ofReal_zero]
  rw [MeasureTheory.integral_zero, mul_zero]

omit [NeZero m] in
/-- The normalized kernel has constant value one at the origin. -/
theorem besselJ_zero (hb : Regular m (1 / 2) [b]) : besselJ b (0 : Mat m) = 1 := by
  rw [besselJ_def, neg_zero, pfq_def, tsum_eq_single 0]
  · exact term_zero [] [b] (0 : Mat m)
  · intro k hk
    rw [term_def]
    refine sum_eq_zero fun κ hκ => ?_
    have hz := zonal_matrix_zero hk hκ
    have hs := hb.shifted_ne_zero (List.mem_singleton_self b) κ
    apply mul_left_cancel₀ hs
    rw [hz, mul_zero, zero_div, mul_zero]

/-- The Bessel differential equations at a simple spectrum. -/
theorem bessel_system (hb : Regular m (1 / 2) [b]) (x : Fin m → ℝ)
    (hd : Function.Injective x) (i : Fin m) :
    let f := fun y : Fin m → ℝ => besselJ b (Matrix.diagonal y)
    (x i : ℂ) * radialD (radialD f i) i x +
      (b - (halfDim m - 1)) * radialD f i x + interaction id f i x = -f x := by
  sorry

/-- The second-kind integral converges for every order at a positive argument. -/
theorem besselK_integral (ν : ℂ) (hx : X.PosDef) :
    EvalOn (cone m) (fun T => etr (-T - X * T⁻¹) * detPow T (ν - halfDim m))
      (besselK ν X) := by
  sorry

/-- Reflection of the order introduces a power of the argument determinant. -/
theorem besselK_reflect (ν : ℂ) (hx : X.PosDef) :
    besselK ν X = detPow X ν * besselK (-ν) X := by
  sorry

/-- Two positive scales reduce to a single symmetric product argument. -/
theorem besselK_two_scales (ν : ℂ) (hx : X.PosDef) (hy : Y.PosDef) :
    EvalOn (cone m) (fun T => etr (-(X * T) - Y * T⁻¹) * detPow T (ν - halfDim m))
      (detPow X (-ν) * besselK ν (sand X Y)) := by
  sorry

/-- The Mellin integral factors when both gamma arguments are in the convergence range. -/
theorem mellin_besselK (hs : Good m s) (hv : Good m (s + ν)) :
    EvalOn (cone m) (fun X => besselK ν X * detPow X (s - halfDim m))
      (gamma m s * gamma m (s + ν)) := by
  sorry

end SFMAT
