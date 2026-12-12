module

public import SFMAT.Basic.Series
public import SFMAT.Basic.Radial

/-!
# Gauss transformations and differential system

Both sides of the transformation formulas lie in the open convergence region
of the matrix series (DLMF §35.7).
-/

public noncomputable section

namespace SFMAT

variable {m : ℕ} [NeZero m] {c : ℂ} {X : Mat m}

/-- Pfaff's transformation on the intersection of the two series domains. -/
theorem gauss_pfaff (a b : ℂ) (hc : Regular m (1 / 2) [c])
    (hl : (1 + X).PosDef) (hu : (1 - X).PosDef) (ht : (1 - X - X).PosDef) :
    pfq [a, b] [c] X = detPow (1 - X) (-a) *
      pfq [a, c - b] [c] (-(X * (1 - X)⁻¹)) := by
  sorry

/-- Euler's transformation for a real symmetric strict contraction. -/
theorem gauss_euler_transform (a b : ℂ) (hc : Regular m (1 / 2) [c])
    (hl : (1 + X).PosDef) (hu : (1 - X).PosDef) :
    pfq [a, b] [c] X = detPow (1 - X) (c - a - b) * pfq [c - a, c - b] [c] X := by
  sorry

/-- Muirhead's Gauss system at distinct eigenvalues inside the unit disk. -/
theorem gauss_system (a b : ℂ) (hc : Regular m (1 / 2) [c]) (x : Fin m → ℝ)
    (hx : ∀ i, |x i| < 1) (hd : Function.Injective x) (i : Fin m) :
    let f := fun y : Fin m → ℝ => pfq [a, b] [c] (Matrix.diagonal y)
    let r := halfDim m - 1
    let z : ℂ := x i
    z * (1 - z) * radialD (radialD f i) i x +
      (c - r - (a + b + 1 - r) * z) * radialD f i x +
      interaction (fun t => t * (1 - t)) f i x = a * b * f x := by
  sorry

end SFMAT
