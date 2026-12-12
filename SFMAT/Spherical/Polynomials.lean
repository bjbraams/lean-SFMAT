module

public import SFMAT.Zonal.Basic

/-!
# Rectangular spherical polynomials and the trace sum

## Main results

* `SFMAT.spherical_rectangle`: the spherical polynomial of the rectangular partition
  `(N, …, N)` is `(det X) ^ N`.
* `SFMAT.sum_zonal`: the zonal polynomials of weight `k` add up to `(tr X) ^ k`.

## References

* DLMF §35.4.
-/

public noncomputable section

namespace SFMAT

variable {m : ℕ}

/-- A rectangular partition has spherical polynomial `(det X) ^ N`. -/
theorem spherical_rectangle (N : ℕ) (X : Mat m) :
    spherical (fun _ => N) X = (X.det : ℂ) ^ N := by
  simp_rw [spherical_def, principalPower_const, det_orthogonal_conj]
  simp

/-- The zonal polynomials of weight `k` of a real symmetric matrix add up to `(tr X) ^ k`. -/
theorem sum_zonal (k : ℕ) {X : Mat m} (hx : X.IsHermitian) :
    ∑ κ ∈ partitions m k, zonal κ X = (X.trace : ℂ) ^ k := by
  sorry

end SFMAT
