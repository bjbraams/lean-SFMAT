module

public import SFMAT.Bessel.Basic
public import SFMAT.Hypergeometric.Basic
public import SFMAT.GammaBeta.Basic
public import SFMAT.Basic.Radial

/-!
# The Bessel differential system and Bessel functions of the second kind

## Main results

* `SFMAT.bessel_system`: on a simple spectrum `SFMAT.besselJ` solves the Bessel system of partial
  differential equations in the eigenvalues.
* `SFMAT.integrableOn_besselK` and `SFMAT.hasIntegralOn_besselK`: the integral defining
  `SFMAT.besselK` converges absolutely for every order.
* `SFMAT.besselK_neg`: `K_ν(X) = (det X) ^ ν K_{-ν}(X)`.
* `SFMAT.besselK_two_scales`: the integral with two scales reduces to one argument.
* `SFMAT.mellin_besselK`: the Mellin transform of `SFMAT.besselK` is `Γₘ(s) Γₘ(s + ν)`.

## References

* Herz, *Bessel functions of matrix argument*.
-/

public noncomputable section

namespace SFMAT

open MeasureTheory

variable {m : ℕ} {b s ν : ℂ} {X Y : Mat m}

/-- The Bessel system of partial differential equations at a simple real spectrum. -/
theorem bessel_system (hb : LowerAdmissible m (1 / 2) [b]) (x : Fin m → ℝ)
    (hd : Function.Injective x) (i : Fin m) :
    (x i : ℂ) * radialDeriv (radialDeriv (fun y => besselJ b (Matrix.diagonal y)) i) i x +
      (b - (dimDivRank m - 1)) * radialDeriv (fun y => besselJ b (Matrix.diagonal y)) i x +
      interaction id (fun y => besselJ b (Matrix.diagonal y)) i x =
        -besselJ b (Matrix.diagonal x) := by
  sorry

/-- The integral defining the Bessel function of the second kind converges absolutely for every
order at a positive definite argument. -/
theorem integrableOn_besselK (ν : ℂ) (hx : X.PosDef) :
    IntegrableOn (fun T : SymMatrix m =>
      etr (-(T : Mat m) - X * (T : Mat m)⁻¹) * detPow (T : Mat m) (ν - dimDivRank m))
      (cone m) (TauCeti.symmetricLebesgue m) := by
  sorry

/-- At a positive definite argument the Bessel function of the second kind is the value of an
absolutely convergent integral. -/
theorem hasIntegralOn_besselK (ν : ℂ) (hx : X.PosDef) :
    HasIntegralOn (cone m) (fun T => etr (-T - X * T⁻¹) * detPow T (ν - dimDivRank m))
      (besselK ν X) := by
  rw [besselK_def]
  exact hasIntegralOn_coneIntegral (integrableOn_besselK ν hx)

/-- Reflecting the order introduces a power of the determinant of the argument. -/
theorem besselK_neg (ν : ℂ) (hx : X.PosDef) :
    besselK ν X = detPow X ν * besselK (-ν) X := by
  sorry

/-- The integral with two positive definite scales reduces to the symmetric product argument. -/
theorem besselK_two_scales (ν : ℂ) (hx : X.PosDef) (hy : Y.PosDef) :
    HasIntegralOn (cone m) (fun T => etr (-(X * T) - Y * T⁻¹) * detPow T (ν - dimDivRank m))
      (detPow X (-ν) * besselK ν (sqrtConj X Y)) := by
  sorry

/-- The Mellin transform of the Bessel function of the second kind factors into two gamma
functions. -/
theorem mellin_besselK (hs : GammaConvergent m s) (hv : GammaConvergent m (s + ν)) :
    HasIntegralOn (cone m) (fun X => besselK ν X * detPow X (s - dimDivRank m))
      (coneGamma m s * coneGamma m (s + ν)) := by
  sorry

end SFMAT
