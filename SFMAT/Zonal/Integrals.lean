module

public import SFMAT.Basic.Zonal
public import SFMAT.Basic.Kernels

/-!
# Product, Laplace and beta integrals of zonal polynomials

The factors use the trace normalization of DLMF §35.4.
-/

public noncomputable section

namespace SFMAT

variable {m : ℕ} [NeZero m] {k : ℕ} {κ : Fin m → ℕ} {X Y S : Mat m} {a b : ℂ}

/-- Orthogonal averaging separates the two nonnegative arguments. -/
theorem zonal_average (hk : κ ∈ shapes m k) (hx : X.PosSemidef) (hy : Y.PosSemidef) :
    Eval (orthogonalHaar m)
      (fun U => zonal κ (sand X ((U : Mat m) * Y * Matrix.transpose (U : Mat m))))
      (zonal κ X * zonal κ Y / zonalMass κ) := by
  sorry

/-- Laplace integration against a Riesz density introduces one shifted factorial. -/
theorem laplace_zonal (hk : κ ∈ shapes m k) (ha : Good m a) (hs : S.PosDef)
    (hy : Y.PosSemidef) :
    EvalOn (cone m) (fun T => etr (-(S * T)) * riesz a T * zonal κ (sand T Y))
      (shifted (1 / 2) a κ * detPow S (-a) * zonal κ (sand S⁻¹ Y)) := by
  sorry

/-- Beta integration acts by a quotient of two shifted factorials. -/
theorem beta_zonal (hk : κ ∈ shapes m k) (ha : Good m a) (hb : Good m b)
    (hy : Y.IsHermitian) :
    EvalOn (interval (1 : Mat m)) (fun U => betaKernel a b U * zonal κ (sand U Y))
      (shifted (1 / 2) a κ / shifted (1 / 2) (a + b) κ * zonal κ Y) := by
  sorry

end SFMAT
