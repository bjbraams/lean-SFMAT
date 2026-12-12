module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Complex.Basic

/-!
# Differential operators in the eigenvalues

The systems of partial differential equations of Muirhead act on functions of the eigenvalues
`x : Fin m → ℝ`.

## Main definitions

* `SFMAT.radialDeriv f i x`: the partial derivative of `f` in the coordinate `xᵢ`.
* `SFMAT.interaction p f i x = (1 / 2) ∑_{j ≠ i} (p(xᵢ) ∂ᵢf - p(xⱼ) ∂ⱼf) / (xᵢ - xⱼ)`: the
  interaction term of the real case, meaningful on a simple spectrum.

## References

* DLMF §§35.5–35.7.
* Muirhead, *Aspects of Multivariate Statistical Theory*, Chapter 7.
-/

public noncomputable section

namespace SFMAT

variable {m : ℕ}

/-- The partial derivative of `f` in the spectral coordinate `xᵢ`. -/
def radialDeriv (f : (Fin m → ℝ) → ℂ) (i : Fin m) (x : Fin m → ℝ) : ℂ :=
  deriv (fun t : ℝ => f (Function.update x i t)) (x i)

/-- The defining formula of `radialDeriv`. -/
theorem radialDeriv_def (f : (Fin m → ℝ) → ℂ) (i : Fin m) (x : Fin m → ℝ) :
    radialDeriv f i x = deriv (fun t : ℝ => f (Function.update x i t)) (x i) := (rfl)

/-- The interaction term `(1 / 2) ∑_{j ≠ i} (p(xᵢ) ∂ᵢf - p(xⱼ) ∂ⱼf) / (xᵢ - xⱼ)` of the real
case, with Jordan multiplicity one. -/
def interaction (p : ℂ → ℂ) (f : (Fin m → ℝ) → ℂ) (i : Fin m) (x : Fin m → ℝ) : ℂ :=
  (1 / 2 : ℂ) * ∑ j ∈ Finset.univ.erase i,
    (p (x i) * radialDeriv f i x - p (x j) * radialDeriv f j x) / ((x i : ℂ) - x j)

/-- The defining formula of `interaction`. -/
theorem interaction_def (p : ℂ → ℂ) (f : (Fin m → ℝ) → ℂ) (i : Fin m) (x : Fin m → ℝ) :
    interaction p f i x =
      (1 / 2 : ℂ) * ∑ j ∈ Finset.univ.erase i,
        (p (x i) * radialDeriv f i x - p (x j) * radialDeriv f j x) / ((x i : ℂ) - x j) := (rfl)

end SFMAT
