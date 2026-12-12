module

public import SFMAT.Integration.Spectral
public import SFMAT.Basic.Series

/-!
# Schur and hypergeometric alternants

The complex Hermitian specialization has Jack parameter one. Scalar functions
in the determinant are evaluated as rank-one series (Gross and Richards,
Special functions of matrix argument I).
-/

public noncomputable section

namespace SFMAT

open Matrix

variable {m : ℕ}

/-- Schur quotient on a simple spectrum, with descending exponents. -/
def schurQuotient (κ : Fin m → ℕ) (x : Fin m → ℝ) : ℂ :=
  (Matrix.of fun i j => (x i : ℂ) ^ (κ j + (m - 1 - j.val))).det / vandermonde x

/-- The descending order fixes the sign of the Vandermonde denominator. -/
theorem schurQuotient_def (κ : Fin m → ℕ) (x : Fin m → ℝ) :
    schurQuotient κ x =
      (Matrix.of fun i j => (x i : ℂ) ^ (κ j + (m - 1 - j.val))).det / vandermonde x := by
  unfold schurQuotient
  rfl

/-- Weight-k term for the unitary specialization on a simple spectrum.
The square root recovers the ordinary hook product from the two equal factors. -/
def unitaryTerm (A B : List ℂ) (x : Fin m → ℝ) (k : ℕ) : ℂ :=
  ∑ κ ∈ shapes m k, weight 1 A B κ * schurQuotient κ x / Real.sqrt (hooks 1 κ).re

/-- The weight factorial cancels against the trace normalization of the Schur term. -/
theorem unitaryTerm_def (A B : List ℂ) (x : Fin m → ℝ) (k : ℕ) :
    unitaryTerm A B x k =
      ∑ κ ∈ shapes m k, weight 1 A B κ * schurQuotient κ x / Real.sqrt (hooks 1 κ).re := by
  unfold unitaryTerm
  rfl

/-- Scalar hypergeometric series with each parameter lowered by the column index. -/
def shiftedScalar (A B : List ℂ) (j : ℕ) (t : ℝ) : ℂ :=
  pfq (A.map fun a => a - j) (B.map fun b => b - j) (diagonal fun _ : Fin 1 => t)

/-- A rank-one diagonal matrix represents the scalar argument. -/
theorem shiftedScalar_def (A B : List ℂ) (j : ℕ) (t : ℝ) :
    shiftedScalar A B j t =
      pfq (A.map fun a => a - j) (B.map fun b => b - j) (diagonal fun _ : Fin 1 => t) := by
  unfold shiftedScalar
  rfl

variable [NeZero m]

/-- At the identity the continuous extension has the hook-content value. -/
theorem schur_at_one {k : ℕ} {κ : Fin m → ℕ} (hk : κ ∈ shapes m k) :
    ∃ f : (Fin m → ℝ) → ℂ, Continuous f ∧
      (∀ x, Function.Injective x → f x = schurQuotient κ x) ∧
      f 1 = shifted 1 m κ / Real.sqrt (hooks 1 κ).re := by
  sorry

/-- Gross–Richards determinant on distinct eigenvalues in the open convergence region. -/
theorem pfq_det {A B : List ℂ} (x : Fin m → ℝ) (hb : Regular m 1 B)
    (hx : Function.Injective x) (hp : A.length ≤ B.length ∨
      A.length = B.length + 1 ∧ ∀ i, |x i| < 1) :
    HasSum (unitaryTerm A B x)
      ((Matrix.of fun i j : Fin m =>
        (x i : ℂ) ^ (m - 1 - j.val) * shiftedScalar A B j.val (x i)).det / vandermonde x) := by
  sorry

end SFMAT
