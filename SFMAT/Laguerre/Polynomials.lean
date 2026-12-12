module

public import SFMAT.Basic.Translation
public import SFMAT.Laguerre.Rectangular

/-!
# Laguerre polynomials of arbitrary shape

The value at zero, transform, orthogonality and Hankel eigenvalue use the
spherical normalization of Herz, Bessel functions of matrix argument.
-/

public noncomputable section

namespace SFMAT

variable {m k l : ℕ} [NeZero m] {κ ν : Fin m → ℕ} {b : ℝ}

/-- The constant term is the generalized factorial of the parameter. -/
theorem laguerre_zero (hb : Good m b) (hk : κ ∈ shapes m k) :
    laguerre b κ 0 = shifted (1 / 2) b κ := by
  sorry

/-- The Laplace transform evaluates the spherical polynomial at the shifted inverse. -/
theorem laplace_laguerre (hb : Good m b) (hk : κ ∈ shapes m k) {S : Mat m} (hs : S.PosDef) :
    EvalOn (cone m) (fun X => etr (-(S * X)) * laguerre b κ X * riesz b X)
      (shifted (1 / 2) b κ * detPow S (-↑b) * spherical κ (1 - S⁻¹)) := by
  sorry

/-- Distinct shapes are orthogonal and the diagonal integral gives the squared norm. -/
theorem laguerre_orthogonal (hb : Good m b) (hk : κ ∈ shapes m k) (hl : ν ∈ shapes m l) :
    EvalOn (cone m) (fun X => laguerre b κ X * laguerre b ν X * etr (-X) * riesz b X)
      (if κ = ν then k.factorial * shifted (1 / 2) b κ / zonalMass κ else 0) := by
  sorry

/-- The damped and dilated polynomial has Hankel eigenvalue determined by weight parity. -/
theorem hankel_laguerre (hb : (m : ℝ) < b) (hk : κ ∈ shapes m k) {Y : Mat m} (hy : Y.PosDef) :
    EvalOn (cone m) (fun X => besselJ b (sand X Y) * etr (-X) *
      laguerre b κ (2 • X) * riesz b X)
      ((-1 : ℂ) ^ k * etr (-Y) * laguerre b κ (2 • Y)) := by
  sorry

/-- A rectangular partition gives the terminating Kummer formula. -/
theorem laguerre_rectangle (hb : Good m b) (N : ℕ) {X : Mat m} (hx : X.IsHermitian) :
    laguerre b (fun _ => N) X = laguerreRect b N X := by
  sorry

end SFMAT
