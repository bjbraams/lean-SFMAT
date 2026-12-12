module

public import SFMAT.Hypergeometric.Basic
public import SFMAT.GammaBeta.Basic
public import Mathlib.MeasureTheory.Function.LpSpace.Basic

/-!
# Laguerre polynomials of matrix argument and the Riesz Hilbert space

## Main definitions

* `SFMAT.laguerre b κ X = [b]κ ∑_{μ ⊆ κ} (κ choose μ) (-1)^|μ| Φμ(X) / [b]μ`: the Laguerre
  polynomial of a partition in the spherical normalization, built from the generalized binomial
  coefficients `SFMAT.binomial`.
* `SFMAT.laguerreRect b N X = [b]κ ₁F₁(-N; b; X)` for the rectangular partition `κ = (N, …, N)`.
* `SFMAT.rieszMeasure m b`: the measure with density `SFMAT.riesz b` on the cone.
* `SFMAT.ConeL2 m b`: the Hilbert space `L²` of the Riesz measure.

## References

* Herz, *Bessel functions of matrix argument*.
-/

public noncomputable section

namespace SFMAT

open MeasureTheory

variable {m : ℕ}

/-- The Laguerre polynomial of the partition `κ` with real parameter `b`, in the spherical
normalization of Herz. It is a polynomial for every `b`; its orthogonality needs
`GammaConvergent m b`. -/
def laguerre (b : ℝ) (κ : Fin m → ℕ) (X : Mat m) : ℂ :=
  partitionPochhammer (1 / 2) b κ * ∑ μ : ↥(subpartitions κ),
    binomial κ μ * (-1) ^ (∑ i, μ.val i) * spherical μ.val X / partitionPochhammer (1 / 2) b μ.val

/-- The defining formula of `laguerre`. -/
theorem laguerre_def (b : ℝ) (κ : Fin m → ℕ) (X : Mat m) :
    laguerre b κ X = partitionPochhammer (1 / 2) b κ * ∑ μ : ↥(subpartitions κ),
      binomial κ μ * (-1) ^ (∑ i, μ.val i) * spherical μ.val X /
        partitionPochhammer (1 / 2) b μ.val := (rfl)

/-- The Laguerre polynomial of the rectangular partition with `m` rows of length `N`, as a
terminating Kummer series. -/
def laguerreRect (b : ℝ) (N : ℕ) (X : Mat m) : ℂ :=
  partitionPochhammer (1 / 2) b (fun _ : Fin m => N) * kummer (-(N : ℂ)) b X

/-- The defining formula of `laguerreRect`. -/
theorem laguerreRect_def (b : ℝ) (N : ℕ) (X : Mat m) :
    laguerreRect b N X =
      partitionPochhammer (1 / 2) b (fun _ : Fin m => N) * kummer (-(N : ℂ)) b X := (rfl)

/-- The Riesz measure with density `riesz b` on the cone and zero outside it. For real `b` the
density is real; it is locally integrable exactly when `GammaConvergent m b`. -/
def rieszMeasure (m : ℕ) (b : ℝ) : Measure (SymMatrix m) :=
  ((TauCeti.symmetricLebesgue m).restrict (cone m)).withDensity fun X =>
    ENNReal.ofReal (riesz b (X : Mat m)).re

/-- The defining formula of `rieszMeasure`. -/
theorem rieszMeasure_def (m : ℕ) (b : ℝ) :
    rieszMeasure m b =
      ((TauCeti.symmetricLebesgue m).restrict (cone m)).withDensity fun X =>
        ENNReal.ofReal (riesz b (X : Mat m)).re := (rfl)

/-- The square integrable complex functions for the Riesz measure. -/
abbrev ConeL2 (m : ℕ) (b : ℝ) := Lp ℂ 2 (rieszMeasure m b)

end SFMAT
