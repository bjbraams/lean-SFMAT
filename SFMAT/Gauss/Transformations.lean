module

public import SFMAT.Hypergeometric.Basic
public import SFMAT.Basic.Radial

/-!
# Transformations and the differential system of the Gauss function

## Main results

* `SFMAT.gauss_pfaff`: Pfaff's transformation.
* `SFMAT.gauss_euler_transform`: Euler's transformation.
* `SFMAT.gauss_system`: on a simple spectrum in `(-1, 1)` the Gauss function solves Muirhead's
  system of partial differential equations in the eigenvalues.

In the transformation formulas both sides lie in the convergence region of the series.

## References

* DLMF §35.7.
* Muirhead, *Aspects of Multivariate Statistical Theory*, Chapter 7.
-/

public noncomputable section

namespace SFMAT

variable {m : ℕ} {c : ℂ} {X : Mat m}

/-- Pfaff's transformation on the intersection of the two series domains. -/
theorem gauss_pfaff (a b : ℂ) (hc : LowerAdmissible m (1 / 2) [c])
    (hl : (1 + X).PosDef) (hu : (1 - X).PosDef) (ht : (1 - X - X).PosDef) :
    pfq [a, b] [c] X = detPow (1 - X) (-a) *
      pfq [a, c - b] [c] (-(X * (1 - X)⁻¹)) := by
  sorry

/-- Euler's transformation for a real symmetric strict contraction. -/
theorem gauss_euler_transform (a b : ℂ) (hc : LowerAdmissible m (1 / 2) [c])
    (hl : (1 + X).PosDef) (hu : (1 - X).PosDef) :
    pfq [a, b] [c] X = detPow (1 - X) (c - a - b) * pfq [c - a, c - b] [c] X := by
  sorry

/-- Muirhead's Gauss system at distinct eigenvalues inside the unit disk. -/
theorem gauss_system (a b : ℂ) (hc : LowerAdmissible m (1 / 2) [c]) (x : Fin m → ℝ)
    (hx : ∀ i, |x i| < 1) (hd : Function.Injective x) (i : Fin m) :
    (x i : ℂ) * (1 - x i) *
        radialDeriv (radialDeriv (fun y => pfq [a, b] [c] (Matrix.diagonal y)) i) i x +
      (c - (dimDivRank m - 1) - (a + b + 1 - (dimDivRank m - 1)) * x i) *
        radialDeriv (fun y => pfq [a, b] [c] (Matrix.diagonal y)) i x +
      interaction (fun t => t * (1 - t)) (fun y => pfq [a, b] [c] (Matrix.diagonal y)) i x =
        a * b * pfq [a, b] [c] (Matrix.diagonal x) := by
  sorry

end SFMAT
