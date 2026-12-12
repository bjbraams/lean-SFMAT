module

public import SFMAT.Basic.Cone
public import SFMAT.Basic.Gamma

/-!
# Densities for cone transforms

Riesz and beta kernels use coordinate Lebesgue measure and include the normalizers
of DLMF §35.3. A parameter in the convergence half-plane has nonzero gamma product.
-/

public noncomputable section

namespace SFMAT

variable {m : ℕ}

/-- Density of the Riesz measure in the open gamma half-plane. -/
def riesz (a : ℂ) (X : Mat m) : ℂ := detPow X (a - halfDim m) / gamma m a

/-- The gamma product normalizes the determinant power. -/
theorem riesz_def (a : ℂ) (X : Mat m) :
    riesz a X =
      detPow X (a - halfDim m) / gamma m a := by
  unfold riesz
  rfl

/-- Normalized beta density on the interval between zero and the identity. -/
def betaKernel (a b : ℂ) (X : Mat m) : ℂ :=
  detPow X (a - halfDim m) * detPow (1 - X) (b - halfDim m) / beta m a b

/-- The density contains one determinant power for each endpoint. -/
theorem betaKernel_def (a b : ℂ) (X : Mat m) :
    betaKernel a b X =
      detPow X (a - halfDim m) * detPow (1 - X) (b - halfDim m) / beta m a b := by
  unfold betaKernel
  rfl

/-- Interchanging the endpoints interchanges the beta parameters. -/
theorem betaKernel_compl (a b : ℂ) (X : Mat m) :
    betaKernel a b (1 - X) = betaKernel b a X := by
  rw [betaKernel, betaKernel, sub_sub_cancel, mul_comm, beta_comm]

/-- A parameter past the cone threshold has nonzero gamma product. -/
theorem Good.gamma_ne_zero {m : ℕ} {a : ℂ} (ha : Good m a) : gamma m a ≠ 0 := by
  refine gamma_ne_zero_of_re fun i => ?_
  rw [Good_iff] at ha
  have hcast : (a - (i.val : ℂ) / 2).re = a.re - (i.val : ℝ) / 2 := by
    rw [Complex.sub_re, Complex.div_ofNat_re, Complex.natCast_re]
  rw [hcast]
  have hi : (i.val : ℝ) ≤ (m : ℝ) - 1 := by
    have hle : (i.val : ℝ) + 1 ≤ m := by exact_mod_cast Nat.succ_le_of_lt i.isLt
    linarith
  linarith [div_le_div_of_nonneg_right hi (by norm_num : (0 : ℝ) ≤ 2)]

end SFMAT
