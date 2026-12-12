module

public import SFMAT.Basic.Cone
public import Mathlib.Analysis.Calculus.Deriv.Basic

/-!
# Cayley identity on the symmetric cone

The symmetric gradient uses half-derivatives off the diagonal (DLMF §35.3).
-/

public noncomputable section

namespace SFMAT

open Matrix

variable {m : ℕ}

/-- Coordinate derivative for the trace pairing in the symmetric subspace. -/
def symD (i j : Fin m) (f : Mat m → ℂ) (X : Mat m) : ℂ :=
  deriv (fun t : ℝ => f (X + (t / 2) • (single i j 1 + single j i 1))) 0

/-- A symmetric direction counts each diagonal entry once. -/
theorem symD_def (i j : Fin m) (f : Mat m → ℂ) (X : Mat m) :
    symD i j f X =
      deriv (fun t : ℝ => f (X + (t / 2) • (single i j 1 + single j i 1))) 0 := by
  unfold symD
  rfl

/-- Determinant of the symmetric gradient by its permutation expansion. -/
def detDeriv (f : Mat m → ℂ) (X : Mat m) : ℂ :=
  ∑ σ : Equiv.Perm (Fin m), ((Equiv.Perm.sign σ : ℤ) : ℂ) *
    (List.finRange m).foldr (fun i g => symD i (σ i) g) f X

/-- Each permutation selects one derivative per row. -/
theorem detDeriv_def (f : Mat m → ℂ) (X : Mat m) :
    detDeriv f X =
      ∑ σ : Equiv.Perm (Fin m), ((Equiv.Perm.sign σ : ℤ) : ℂ) *
        (List.finRange m).foldr (fun i g => symD i (σ i) g) f X := by
  unfold detDeriv
  rfl

/-- The determinant differential operator lowers the exponent by one on the cone. -/
theorem detDeriv_det_cpow [NeZero m] (s : ℂ) {X : Mat m} (hx : X.PosDef) :
    detDeriv (fun Y => detPow Y s) X =
      (∏ i : Fin m, (s + i.val / 2)) * detPow X (s - 1) := by
  sorry

end SFMAT
