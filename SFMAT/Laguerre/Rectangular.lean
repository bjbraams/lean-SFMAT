module

public import SFMAT.Basic.Series
public import SFMAT.Basic.Kernels

/-!
# Rectangular Laguerre polynomials

The terminating Kummer expression gives the Laplace image and Hankel eigenfunctions
for rectangular diagrams (Herz, Bessel functions of matrix argument).
-/

public noncomputable section

namespace SFMAT

variable {m : ℕ}

/-- Laguerre polynomial of rectangular shape with row length N in rank m. -/
def laguerreRect (b : ℝ) (N : ℕ) (X : Mat m) : ℂ :=
  shifted (1 / 2) b (fun _ : Fin m => N) * kummer (-(N : ℂ)) b X

/-- A rectangular diagram gives a terminating Kummer series. -/
theorem laguerreRect_def (b : ℝ) (N : ℕ) (X : Mat m) :
    laguerreRect b N X =
      shifted (1 / 2) b (fun _ : Fin m => N) * kummer (-(N : ℂ)) b X := by
  unfold laguerreRect
  rfl

variable [NeZero m] {b : ℝ} {S Y : Mat m}

/-- The Laplace image involves the Nth power of a single determinant. -/
theorem laplace_laguerreRect (hb : Good m b) (hs : S.PosDef) (N : ℕ) :
    EvalOn (cone m) (fun X => etr (-(S * X)) * laguerreRect b N X * riesz b X)
      (shifted (1 / 2) b (fun _ : Fin m => N) * detPow S (-↑b) *
        ((1 - S⁻¹).det : ℂ) ^ N) := by
  sorry

/-- The parity of mN determines the eigenvalue of the Hankel transform. -/
theorem hankel_laguerreRect (hb : (m : ℝ) < b) (hy : Y.PosDef) (N : ℕ) :
    EvalOn (cone m) (fun X => besselJ b (sand X Y) * etr (-X) *
      laguerreRect b N (2 • X) * riesz b X)
      ((-1 : ℂ) ^ (m * N) * etr (-Y) * laguerreRect b N (2 • Y)) := by
  sorry

end SFMAT
