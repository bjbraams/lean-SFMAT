module

public import SFMAT.Distributions.Gamma
public import SFMAT.Basic.Frames
public import SFMAT.Integration.Spectral

/-!
# Noncentral transforms, beta independence and projection averages

The gamma scale convention and the unordered spectral density follow
Muirhead, Aspects of Multivariate Statistical Theory, Chapter 3.
The sum and symmetric ratio of two gamma arguments factors into one gamma
density and one beta density.
-/

public noncomputable section

namespace SFMAT

open MeasureTheory Matrix

variable {m : ℕ} [NeZero m] {a b : ℝ} {C S H : Mat m}

/-- For positive rank, parameters past the gamma threshold remain there when added. -/
theorem Good.add {a b : ℂ} (ha : Good m a) (hb : Good m b) : Good m (a + b) := by
  rw [Good_iff] at ha hb ⊢
  rw [Complex.add_re]
  have hm : (1 : ℝ) ≤ m := by
    rw [← Nat.cast_one]
    exact Nat.cast_le.mpr (NeZero.one_le : 1 ≤ m)
  have h₀ : 0 ≤ ((m : ℝ) - 1) / 2 := div_nonneg (sub_nonneg.mpr hm) zero_le_two
  exact lt_of_lt_of_le ha (le_add_of_nonneg_right (lt_of_le_of_lt h₀ hb).le)

/-- Shifting two numbers by the same amount and then adding that shift restores their sum. -/
theorem sub_add_sub_add_cancel (x y z : ℂ) : (x - z) + (y - z) + z = x + y - z := by
  rw [sub_eq_add_neg, sub_eq_add_neg, sub_eq_add_neg]
  calc
    (x + -z) + (y + -z) + z = x + y + (-z + -z + z) := by ac_rfl
    _ = x + y + (-z + (-z + z)) := by rw [add_assoc (-z) (-z) z]
    _ = x + y + (-z + 0) := by rw [neg_add_cancel]
    _ = x + y + -z := by rw [add_zero]

omit [NeZero m] in
/-- The Jacobian power cancels one symmetric shift and leaves the shift of the sum. -/
theorem halfDim_exponents (a b : ℝ) :
    (↑a - halfDim m) + (↑b - halfDim m) + halfDim m = ↑(a + b) - halfDim m := by
  rw [Complex.ofReal_add, sub_add_sub_add_cancel]

open scoped MatrixOrder in
omit [NeZero m] in
/-- Symmetric products along a partition of the identity reassemble to the first factor. -/
theorem sand_add_compl {T U : Mat m} (hT : T.PosSemidef) : sand T U + sand T (1 - U) = T := by
  rw [sand_def, sand_def, ← add_mul, ← mul_add, add_comm U (1 - U), sub_add_cancel, mul_one,
    CFC.sqrt_mul_sqrt_self T hT.nonneg]

omit [NeZero m] in
/-- The exponential trace multiplies over addition. -/
theorem etr_add (X Y : Mat m) : etr (X + Y) = etr X * etr Y := by
  rw [etr_def, etr_def, etr_def, Matrix.trace_add, Real.exp_add, Complex.ofReal_mul]

omit [NeZero m] in
/-- A left factor distributes through the exponential trace of a negated sum. -/
theorem etr_neg_mul_add (A X Y : Mat m) :
    etr (-(A * (X + Y))) = etr (-(A * X)) * etr (-(A * Y)) := by
  rw [mul_add, neg_add, etr_add]

omit [NeZero m] in
/-- The determinant of a symmetric product is the product of the determinants. -/
theorem det_sand {T : Mat m} (hT : T.PosSemidef) (U : Mat m) :
    (sand T U).det = T.det * U.det := by
  rw [sand_def, det_mul, det_mul, hT.det_sqrt, RCLike.sqrt_real, mul_right_comm, ← sq,
    Real.sq_sqrt hT.det_nonneg]

omit [NeZero m] in
/-- Determinant powers add in the exponent when the determinant is positive. -/
theorem detPow_add {X : Mat m} (hx : 0 < X.det) (z w : ℂ) :
    detPow X (z + w) = detPow X z * detPow X w := by
  rw [detPow_def, detPow_def, detPow_def,
    Complex.cpow_add _ _ (Complex.ofReal_ne_zero.mpr hx.ne')]

omit [NeZero m] in
/-- Three determinant powers multiply to the power of the summed exponents. -/
theorem detPow_mul_mul {X : Mat m} (hx : 0 < X.det) (z w u : ℂ) :
    detPow X z * detPow X w * detPow X u = detPow X (z + w + u) := by
  rw [← detPow_add hx z w, ← detPow_add hx (z + w) u]

omit [NeZero m] in
/-- Negated real exponents of one positive determinant multiply to the summed exponent. -/
theorem detPow_neg_add (hC : 0 < C.det) (a b : ℝ) :
    detPow C (-↑a) * detPow C (-↑b) = detPow C (-↑(a + b)) := by
  rw [detPow_def, detPow_def, detPow_def,
    ← Complex.cpow_add _ _ (Complex.ofReal_ne_zero.mpr hC.ne'), ← neg_add, ← Complex.ofReal_add]

omit [NeZero m] in
/-- A symmetric product splits a determinant power into the two matrix factors. -/
theorem detPow_sand {T U : Mat m} (hT : T.PosDef) (hU : U.PosDef) (z : ℂ) :
    detPow (sand T U) z = detPow T z * detPow U z := by
  rw [detPow_def, det_sand hT.posSemidef U, Complex.ofReal_mul,
    Complex.mul_cpow_ofReal_nonneg (PosDef.det_pos hT).le (PosDef.det_pos hU).le, detPow_def,
    detPow_def]

/-- Multiplying by the two denominators clears both divisions. -/
theorem mul_div_mul_div_mul (a b c d q g k : ℂ) (hg : g ≠ 0) (hk : k ≠ 0) :
    (a * (b / g)) * (c * (d / k)) * q * (g * k) = a * b * c * d * q := by
  rw [div_eq_mul_inv, div_eq_mul_inv]
  calc
    (a * (b * g⁻¹)) * (c * (d * k⁻¹)) * q * (g * k) =
        a * b * c * d * q * (g⁻¹ * g) * (k⁻¹ * k) := by ac_rfl
    _ = a * b * c * d * q * 1 * 1 := by rw [inv_mul_cancel₀ hg, inv_mul_cancel₀ hk]
    _ = a * b * c * d * q := by rw [mul_one, mul_one]

/-- A repeated denominator cancels between an inner quotient and an outer factor. -/
theorem mul_div_beta_cancel (f x y p g : ℂ) (hp : p ≠ 0) (hg : g ≠ 0) :
    (f * (x / g)) * (y / (p / g)) * p = f * x * y := by
  rw [div_eq_mul_inv, div_eq_mul_inv, div_eq_mul_inv, mul_inv, inv_inv]
  calc
    (f * (x * g⁻¹)) * (y * (p⁻¹ * g)) * p = f * x * y * (g⁻¹ * g) * (p⁻¹ * p) := by ac_rfl
    _ = f * x * y * 1 * 1 := by rw [inv_mul_cancel₀ hg, inv_mul_cancel₀ hp]
    _ = f * x * y := by rw [mul_one, mul_one]

omit [NeZero m] in
/-- Restoring the gamma normalizers turns the split densities into the joint numerator. -/
theorem gammaDensity_sand_mul_gamma (ha : Good m a) (hb : Good m b) (hc : C.PosDef)
    {T U : Mat m} (ht : T.PosDef) (hu : U.PosDef) (hv : (1 - U).PosDef) :
    gammaDensity a C (sand T U) * gammaDensity b C (sand T (1 - U)) * detPow T (halfDim m) *
        (gamma m a * gamma m b) =
      detPow C (-↑(a + b)) * etr (-(C⁻¹ * T)) * detPow T (↑(a + b) - halfDim m) *
        detPow U (↑a - halfDim m) * detPow (1 - U) (↑b - halfDim m) := by
  rw [gammaDensity_def, gammaDensity_def, riesz_def, riesz_def,
    mul_div_mul_div_mul _ _ _ _ _ _ _ ha.gamma_ne_zero hb.gamma_ne_zero, detPow_sand ht hu,
    detPow_sand ht hv]
  calc
    (detPow C (-↑a) * etr (-(C⁻¹ * sand T U))) *
        (detPow T (↑a - halfDim m) * detPow U (↑a - halfDim m)) *
        (detPow C (-↑b) * etr (-(C⁻¹ * sand T (1 - U)))) *
        (detPow T (↑b - halfDim m) * detPow (1 - U) (↑b - halfDim m)) *
        detPow T (halfDim m) =
      detPow C (-↑a) * detPow C (-↑b) *
        (etr (-(C⁻¹ * sand T U)) * etr (-(C⁻¹ * sand T (1 - U)))) *
        (detPow T (↑a - halfDim m) * detPow T (↑b - halfDim m) * detPow T (halfDim m)) *
        detPow U (↑a - halfDim m) * detPow (1 - U) (↑b - halfDim m) := by ac_rfl
    _ =
      detPow C (-↑(a + b)) * etr (-(C⁻¹ * T)) * detPow T (↑(a + b) - halfDim m) *
        detPow U (↑a - halfDim m) * detPow (1 - U) (↑b - halfDim m) := by
      rw [detPow_neg_add (PosDef.det_pos hc) a b, ← etr_neg_mul_add, sand_add_compl ht.posSemidef,
        detPow_mul_mul (PosDef.det_pos ht), halfDim_exponents a b]

/-- Restoring the gamma normalizers cancels the beta denominator against the joint gamma factor. -/
theorem gammaDensity_betaKernel_mul_gamma (ha : Good m a) (hb : Good m b) {T U : Mat m} :
    gammaDensity (a + b) C T * betaKernel a b U * (gamma m a * gamma m b) =
      detPow C (-↑(a + b)) * etr (-(C⁻¹ * T)) * detPow T (↑(a + b) - halfDim m) *
        detPow U (↑a - halfDim m) * detPow (1 - U) (↑b - halfDim m) := by
  have hgab : gamma m (↑a + ↑b) ≠ 0 := (Good.add ha hb).gamma_ne_zero
  rw [gammaDensity_def, riesz_def, betaKernel_def, beta_def, Complex.ofReal_add,
    mul_div_beta_cancel _ _ _ _ _ (mul_ne_zero ha.gamma_ne_zero hb.gamma_ne_zero) hgab]
  ac_rfl

/-- The noncentral density at unit scale has the stated Laplace transform,
which includes the probability normalization at zero. -/
theorem noncentral_laplace (ha : Good m a) (hh : H.PosSemidef) (hs : S.PosSemidef) :
    EvalOn (cone m) (fun X => etr (-(S * X)) * etr (-X - H) *
      besselJ a (-(sand X H)) * riesz a X)
      (detPow (1 + S) (-↑a) * etr (-H + H * (1 + S)⁻¹)) := by
  sorry

/-- The joint density after sum and symmetric ratio substitution factors into
gamma and beta densities, including the Jacobian of the ratio substitution. -/
theorem gamma_sum_ratio (ha : Good m a) (hb : Good m b) (hc : C.PosDef)
    {T U : Mat m} (ht : T.PosDef) (hu : U.PosDef) (hv : (1 - U).PosDef) :
    gammaDensity a C (sand T U) * gammaDensity b C (sand T (1 - U)) * detPow T (halfDim m) =
      gammaDensity (a + b) C T * betaKernel a b U := by
  apply mul_right_cancel₀ (mul_ne_zero ha.gamma_ne_zero hb.gamma_ne_zero)
  rw [gammaDensity_sand_mul_gamma ha hb hc ht hu hv, gammaDensity_betaKernel_mul_gamma ha hb]

/-- The unordered gamma eigenvalue density integrates to one for any positive scale. -/
theorem gamma_spectrum_mass (ha : Good m a) (hc : C.PosDef) :
    Eval (volume.restrict {x : Fin m → ℝ | ∀ i, 0 < x i})
      (fun x => (spectralConstant m : ℂ) * |vandermonde x| *
        detPow (diagonal x) (↑a - halfDim m) / (gamma m a * detPow C a) *
        pfq₂ [] [] (-(diagonal x)) C⁻¹) 1 := by
  sorry

/-- Exponential normalizer for a uniform rank-m orthogonal projection. -/
theorem projection_normalizer {l : ℕ} (h : m ≤ l) {B : Mat l} (hb : B.IsHermitian) :
    Eval (orthogonalHaar l) (fun U => etr (B * (frame h U * (frame h U)ᵀ)))
      (pfq₂ [] [] B (diagonal fun i => if i.val < m then 1 else 0)) := by
  sorry

end SFMAT
