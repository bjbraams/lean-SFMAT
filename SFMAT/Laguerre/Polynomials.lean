module

public import SFMAT.Laguerre.Basic
public import SFMAT.Zonal.Translation
public import SFMAT.Spherical.Polynomials

/-!
# Laguerre polynomials of matrix argument

## Main results

* `SFMAT.laguerre_zero`: the value at the zero matrix is `[b]κ`.
* `SFMAT.laplace_laguerre`: the Laplace transform against the Riesz density.
* `SFMAT.laguerre_orthogonal`: orthogonality for `etr (-X)` times the Riesz density, with the
  squared norms.
* `SFMAT.hankel_laguerre`: `X ↦ etr (-X) L_κ(2X)` is an eigenfunction of the Hankel transform
  with eigenvalue `(-1) ^ |κ|`.
* `SFMAT.laguerre_rectangle`: for a rectangular partition the Laguerre polynomial is a
  terminating Kummer series, with the corollaries `SFMAT.laplace_laguerreRect` and
  `SFMAT.hankel_laguerreRect`.

## References

* Herz, *Bessel functions of matrix argument*.
-/

public noncomputable section

namespace SFMAT

variable {m k l : ℕ} {κ ν : Fin m → ℕ} {b : ℝ}

/-- At the zero matrix the Laguerre polynomial takes the value `[b]κ`, for every parameter. -/
theorem laguerre_zero (hκ : Antitone κ) : laguerre b κ 0 = partitionPochhammer (1 / 2) b κ := by
  sorry

/-- The Laplace transform of a Laguerre polynomial against the Riesz density evaluates the
spherical polynomial at `1 - S⁻¹`. -/
theorem laplace_laguerre (hb : GammaConvergent m b) (hκ : Antitone κ) {S : Mat m}
    (hs : S.PosDef) :
    HasIntegralOn (cone m) (fun X => etr (-(S * X)) * laguerre b κ X * riesz b X)
      (partitionPochhammer (1 / 2) b κ * detPow S (-↑b) * spherical κ (1 - S⁻¹)) := by
  sorry

/-- Laguerre polynomials of distinct partitions are orthogonal for `etr (-X)` times the Riesz
density, and the squared norm is `k! [b]κ / Cκ(1)`. -/
theorem laguerre_orthogonal (hb : GammaConvergent m b) (hk : κ ∈ partitions m k)
    (hl : ν ∈ partitions m l) :
    HasIntegralOn (cone m) (fun X => laguerre b κ X * laguerre b ν X * etr (-X) * riesz b X)
      (if κ = ν then k.factorial * partitionPochhammer (1 / 2) b κ / zonalMass κ else 0) := by
  sorry

/-- The damped and dilated Laguerre polynomial is an eigenfunction of the Hankel transform with
eigenvalue `(-1) ^ k`. -/
theorem hankel_laguerre (hb : (m : ℝ) < b) (hk : κ ∈ partitions m k) {Y : Mat m}
    (hy : Y.PosDef) :
    HasIntegralOn (cone m) (fun X => besselJ b (sqrtConj X Y) * etr (-X) *
      laguerre b κ (2 • X) * riesz b X)
      ((-1 : ℂ) ^ k * etr (-Y) * laguerre b κ (2 • Y)) := by
  sorry

/-- For a rectangular partition the Laguerre polynomial is the terminating Kummer series. -/
theorem laguerre_rectangle (hb : GammaConvergent m b) (N : ℕ) {X : Mat m} (hx : X.IsHermitian) :
    laguerre b (fun _ => N) X = laguerreRect b N X := by
  sorry

/-- The Laplace transform of a rectangular Laguerre polynomial against the Riesz density. -/
theorem laplace_laguerreRect (hb : GammaConvergent m b) {S : Mat m} (hs : S.PosDef) (N : ℕ) :
    HasIntegralOn (cone m) (fun X => etr (-(S * X)) * laguerreRect b N X * riesz b X)
      (partitionPochhammer (1 / 2) b (fun _ : Fin m => N) * detPow S (-↑b) *
        ((1 - S⁻¹).det : ℂ) ^ N) := by
  have h := laplace_laguerre hb (fun _ _ _ => le_rfl : Antitone fun _ : Fin m => N) hs
  rw [spherical_rectangle] at h
  refine h.congr_symm fun X => ?_
  rw [laguerre_rectangle hb N (isHermitian_coe X)]

/-- The damped and dilated rectangular Laguerre polynomial is a Hankel eigenfunction with
eigenvalue `(-1) ^ (m N)`. -/
theorem hankel_laguerreRect (hb : (m : ℝ) < b) {Y : Mat m} (hy : Y.PosDef) (N : ℕ) :
    HasIntegralOn (cone m) (fun X => besselJ b (sqrtConj X Y) * etr (-X) *
      laguerreRect b N (2 • X) * riesz b X)
      ((-1 : ℂ) ^ (m * N) * etr (-Y) * laguerreRect b N (2 • Y)) := by
  have hN : (fun _ : Fin m => N) ∈ partitions m (m * N) :=
    mem_partitions.mpr ⟨fun _ _ _ => le_rfl, by simp⟩
  have hgc : GammaConvergent m b := by
    rw [gammaConvergent_iff, Complex.ofReal_re]
    linarith
  have h2 {Z : Mat m} (hz : Z.IsHermitian) : (2 • Z).IsHermitian := by
    rw [two_nsmul]
    exact hz.add hz
  have h := hankel_laguerre hb hN hy
  rw [laguerre_rectangle hgc N (h2 hy.isHermitian)] at h
  refine h.congr_symm fun X => ?_
  rw [laguerre_rectangle hgc N (h2 (isHermitian_coe X))]

end SFMAT
