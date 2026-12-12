module

public import SFMAT.Basic.Series
public import SFMAT.Basic.Kernels

/-!
# Kummer transformation and beta integral

Kummer's function of the first kind has a compact integral in the beta range
(DLMF §35.6).
-/

public noncomputable section

namespace SFMAT

variable {m : ℕ} [NeZero m] {a c : ℂ} {X : Mat m}

/-- The transformation exchanges the upper parameter with its complement. -/
theorem kummer_transform (hc : Regular m (1 / 2) [c]) (a : ℂ) (hx : X.IsHermitian) :
    kummer a c X = etr X * kummer (c - a) c (-X) := by
  sorry

/-- The beta average of a trace exponential gives Kummer's function. -/
theorem kummer_integral (ha : Good m a) (hb : Good m (c - a)) (hx : X.IsHermitian) :
    EvalOn (interval (1 : Mat m)) (fun U => betaKernel a (c - a) U * etr (U * X))
      (kummer a c X) := by
  sorry

end SFMAT
