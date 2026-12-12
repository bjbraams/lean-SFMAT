module

public import SFMAT.Basic.Series
public import SFMAT.Basic.Kernels

/-!
# Euler integral and summation at the identity

The Euler representation is restricted to the open interval from −I to I
where the defining series converges (DLMF §35.7).
-/

public noncomputable section

namespace SFMAT

variable {m : ℕ} [NeZero m] {a b c : ℂ}

/-- Euler's beta integral for symmetric arguments with spectrum in the unit disk. -/
theorem gauss_euler (a : ℂ) (hb : Good m b) (hcb : Good m (c - b)) {X : Mat m}
    (hu : (1 - X).PosDef) (hl : (1 + X).PosDef) :
    EvalOn (interval (1 : Mat m))
      (fun U => betaKernel b (c - b) U * detPow (1 - sand U X) (-a))
      (pfq [a, b] [c] X) := by
  sorry

/-- Gauss summation with excess in the gamma half-plane. -/
theorem gauss_at_one (hb : Good m b) (hcb : Good m (c - b)) (he : Good m (c - a - b)) :
    HasSum (term [a, b] [c] (1 : Mat m))
      (gamma m c * gamma m (c - a - b) / (gamma m (c - a) * gamma m (c - b))) := by
  sorry

/-- Terminating Gauss summation needs only admissibility of the lower parameter. -/
theorem gauss_neg_nat_at_one (N : ℕ) (b : ℂ) (hc : Regular m (1 / 2) [c]) :
    pfq [-(N : ℂ), b] [c] (1 : Mat m) =
      shifted (1 / 2) (c - b) (fun _ : Fin m => N) /
        shifted (1 / 2) c (fun _ : Fin m => N) := by
  sorry

end SFMAT
