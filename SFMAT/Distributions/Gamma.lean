module

public import SFMAT.Basic.Series
public import SFMAT.Basic.Kernels

/-!
# Matrix gamma laws

The scale C is twice the covariance in the Wishart convention
(Muirhead, Aspects of Multivariate Statistical Theory, Chapter 3).
-/

public noncomputable section

namespace SFMAT

variable {m : ℕ}

/-- Density on the cone for real shape above the gamma threshold and positive scale. -/
def gammaDensity (a : ℝ) (C X : Mat m) : ℂ :=
  detPow C (-↑a) * etr (-(C⁻¹ * X)) * riesz a X

/-- The scale contributes both a determinant and an inverse trace factor. -/
theorem gammaDensity_def (a : ℝ) (C X : Mat m) :
    gammaDensity a C X =
      detPow C (-↑a) * etr (-(C⁻¹ * X)) * riesz a X := by
  unfold gammaDensity
  rfl

variable [NeZero m] {a : ℝ} {C S Y : Mat m}

/-- The Laplace transform of the gamma density, including normalization at zero. -/
theorem gammaDensity_laplace (ha : Good m a) (hc : C.PosDef) (hs : S.PosSemidef) :
    EvalOn (cone m) (fun X => gammaDensity a C X * etr (-(S * X)))
      (detPow (1 + C * S) (-↑a)) := by
  sorry

/-- The zonal moment multiplies the scale polynomial by a shifted factorial. -/
theorem gammaDensity_zonal (ha : Good m a) (hc : C.PosDef) (hy : Y.PosSemidef)
    {k : ℕ} {κ : Fin m → ℕ} (hk : κ ∈ shapes m k) :
    EvalOn (cone m) (fun X => gammaDensity a C X * zonal κ (sand X Y))
      (shifted (1 / 2) a κ * zonal κ (sand C Y)) := by
  sorry

/-- Integrating up to a positive matrix gives the largest-root law at scalar bounds. -/
theorem gammaDensity_interval (ha : Good m a) (hc : C.PosDef) (hy : Y.PosDef) :
    EvalOn (interval Y) (gammaDensity a C)
      (gamma m (halfDim m) / gamma m (a + halfDim m) * detPow Y a / detPow C a *
        kummer a (a + halfDim m) (-(sand Y C⁻¹))) := by
  sorry

end SFMAT
