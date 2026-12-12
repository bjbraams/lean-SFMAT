module

public import SFMAT.Basic.Series
public import SFMAT.Basic.Radial
public import SFMAT.Basic.SecondKind

/-!
# Confluent differential equations and Tricomi integrals

The two solutions of the confluent system on the real cone (DLMF §35.6).
-/

public noncomputable section

namespace SFMAT

variable {m : ℕ} [NeZero m] {a c : ℂ} {X : Mat m}

/-- Kummer's differential system at a simple real spectrum. -/
theorem kummer_system (a : ℂ) (hc : Regular m (1 / 2) [c]) (x : Fin m → ℝ)
    (hd : Function.Injective x) (i : Fin m) :
    let f := fun y : Fin m → ℝ => kummer a c (Matrix.diagonal y)
    (x i : ℂ) * radialD (radialD f i) i x +
      (c - (halfDim m - 1) - x i) * radialD f i x + interaction id f i x = a * f x := by
  sorry

/-- Absolute convergence of Tricomi's integral at positive definite arguments. -/
theorem psi_integral (ha : Good m a) (c : ℂ) (hx : X.PosDef) :
    EvalOn (cone m) (fun T => etr (-(X * T)) * riesz a T * detPow (1 + T) (c - a - halfDim m))
      (psi a c X) := by
  sorry

/-- At the origin the extra decay condition gives a quotient of gamma products. -/
theorem psi_zero (ha : Good m a) (hc : Good m (halfDim m - c)) :
    EvalOn (cone m) (fun T => riesz a T * detPow (1 + T) (c - a - halfDim m))
      (gamma m (halfDim m - c) / gamma m (a + halfDim m - c)) ∧
    psi a c (0 : Mat m) = gamma m (halfDim m - c) / gamma m (a + halfDim m - c) := by
  sorry

/-- Tricomi's transformation where both defining integrals converge. -/
theorem psi_transform (ha : Good m a) (hb : Good m (a + halfDim m - c)) (hx : X.PosDef) :
    psi a c X = detPow X (halfDim m - c) * psi (a + halfDim m - c) (2 * halfDim m - c) X := by
  sorry

end SFMAT
