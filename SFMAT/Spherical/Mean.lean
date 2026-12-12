module

public import SFMAT.Basic.Powers
import Mathlib.Basic.Complex.BigOperators
import Mathlib.Data.Fin.SuccPred

/-!
# Spherical product formula

Spherical functions of the real cone (Faraut and Korányi, Analysis on
Symmetric Cones, Chapters XI and XIV).
-/

public noncomputable section

namespace SFMAT

open Matrix

variable {m : ℕ} [NeZero m] {X Y : Mat m}

omit [NeZero m] in
/-- The spherical mean is normalized at the identity for every complex exponent. -/
theorem sphericalMean_one (s : Fin m → ℂ) : sphericalMean s 1 = 1 := by
  rw [sphericalMean_def]
  have horth : ∀ U : orthogonalGroup (Fin m) ℝ, (U : Mat m) * (U : Mat m)ᵀ = 1 := by
    intro U
    have hmem : (U : Mat m) ∈ unitary (Mat m) := by
      simpa only [orthogonalGroup, unitaryGroup] using U.property
    have hU : (U : Mat m) * star (U : Mat m) = 1 := (Unitary.mem_iff.mp hmem).2
    simpa [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial] using hU
  have hone : vectorPower s (1 : Mat m) = 1 := by
    rw [vectorPower_def]
    exact Finset.prod_eq_one fun i _ => by rw [minor_one, Complex.ofReal_one, Complex.one_cpow]
  simp_rw [mul_one, horth, hone, integral_orthogonalHaar_const]

/-- The spherical mean separates products after averaging over relative rotations. -/
theorem spherical_product (s : Fin m → ℂ) (hx : X.PosDef) (hy : Y.PosDef) :
    Eval (orthogonalHaar m)
      (fun U => sphericalMean s (sand X ((U : Mat m) * Y * (U : Mat m)ᵀ)))
      (sphericalMean s X * sphericalMean s Y) := by
  sorry

omit [NeZero m] in
/-- On the cone the integral exponent mean agrees with the spherical polynomial. -/
theorem sphericalMean_nat {κ : Fin m → ℕ} {k : ℕ} (hk : κ ∈ shapes m k) (hx : X.PosDef) :
    sphericalMean (fun i => κ i) X = spherical κ X := by
  have hdec : ∀ i j : Fin m, i ≤ j → κ j ≤ κ i := by
    rw [shapes_def, Finset.mem_filter] at hk
    exact hk.2.1
  rw [sphericalMean_def, spherical_def]
  refine congr_arg (MeasureTheory.integral (orthogonalHaar m)) (funext fun U => ?_)
  have hpos : ((U : Mat m) * X * (U : Mat m)ᵀ).PosDef := by
    have hmem : (U : Mat m) ∈ unitary (Mat m) := by
      simpa only [orthogonalGroup, unitaryGroup] using U.property
    have hunit : IsUnit (U : Mat m) := Unitary.isUnit_coe (U := ⟨(U : Mat m), hmem⟩)
    rw [← Matrix.conjTranspose_eq_transpose_of_trivial (U : Mat m)]
    exact (hunit.posDef_star_right_conjugate_iff (x := X)).mpr hx
  rw [vectorPower_def, principalPower_def, Complex.ofReal_prod]
  refine Finset.prod_congr rfl fun i _ => ?_
  have hminor : 0 < minor ((U : Mat m) * X * (U : Mat m)ᵀ) i := by
    rw [minor_def]
    exact (hpos.submatrix (Fin.castLE_injective i.isLt)).det_pos
  by_cases hlt : i.val + 1 < m
  · simp only [dite_eq_left hlt]
    have hle : κ ⟨i.val + 1, hlt⟩ ≤ κ i :=
      hdec i ⟨i.val + 1, hlt⟩ (by rw [Fin.le_def]; exact Nat.le_succ _)
    rw [← Nat.cast_sub hle]
    exact (Complex.ofReal_cpow hminor.le _).symm.trans
      (congrArg Complex.ofReal (Real.rpow_natCast _ _))
  · simp only [dite_eq_right hlt, sub_zero, Nat.sub_zero]
    exact (Complex.ofReal_cpow hminor.le _).symm.trans
      (congrArg Complex.ofReal (Real.rpow_natCast _ _))

end SFMAT
