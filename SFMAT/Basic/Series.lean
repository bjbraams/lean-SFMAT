module

public import SFMAT.Basic.Zonal

/-!
# Hypergeometric functions of one and two matrix arguments

The series are grouped by weight as in DLMF §35.7. The total sums are used
on domains of convergence.
-/

public noncomputable section

namespace SFMAT

variable {m : ℕ}

/-- Homogeneous term of weight k in the one-argument expansion. -/
def term (A B : List ℂ) (X : Mat m) (k : ℕ) : ℂ :=
  ∑ κ ∈ shapes m k, weight (1 / 2) A B κ * zonal κ X / k.factorial

/-- Each shape of the given weight contributes one zonal polynomial. -/
theorem term_def (A B : List ℂ) (X : Mat m) (k : ℕ) :
    term A B X k =
      ∑ κ ∈ shapes m k, weight (1 / 2) A B κ * zonal κ X / k.factorial := by
  unfold term
  rfl

/-- Homogeneous term for two spectra with one normalization factor removed. -/
def term₂ (A B : List ℂ) (X Y : Mat m) (k : ℕ) : ℂ :=
  ∑ κ ∈ shapes m k, weight (1 / 2) A B κ * zonal κ X * zonal κ Y /
    (k.factorial * zonalMass κ)

/-- Each pair of zonal values shares a single normalization. -/
theorem term₂_def (A B : List ℂ) (X Y : Mat m) (k : ℕ) :
    term₂ A B X Y k =
      ∑ κ ∈ shapes m k, weight (1 / 2) A B κ * zonal κ X * zonal κ Y /
        (k.factorial * zonalMass κ) := by
  unfold term₂
  rfl

/-- Hypergeometric series of one real symmetric matrix argument. -/
def pfq (A B : List ℂ) (X : Mat m) : ℂ := ∑' k, term A B X k

/-- The outer sum runs over all weights. -/
theorem pfq_def (A B : List ℂ) (X : Mat m) :
    pfq A B X =
      ∑' k, term A B X k := by
  unfold pfq
  rfl

/-- Hypergeometric series of two real symmetric matrix arguments. -/
def pfq₂ (A B : List ℂ) (X Y : Mat m) : ℂ := ∑' k, term₂ A B X Y k

/-- The two spectra contribute at the same weight. -/
theorem pfq₂_def (A B : List ℂ) (X Y : Mat m) :
    pfq₂ A B X Y =
      ∑' k, term₂ A B X Y k := by
  unfold pfq₂
  rfl

/-- Kummer's function of the first kind. -/
def kummer (a c : ℂ) (X : Mat m) : ℂ := pfq [a] [c] X

/-- Kummer’s series has one upper and one lower parameter. -/
theorem kummer_def (a c : ℂ) (X : Mat m) :
    kummer a c X =
      pfq [a] [c] X := by
  unfold kummer
  rfl

/-- Normalized Bessel kernel with lower parameter b. -/
def besselJ (b : ℂ) (X : Mat m) : ℂ := pfq [] [b] (-X)

/-- The Bessel series has a negated argument and no upper parameter. -/
theorem besselJ_def (b : ℂ) (X : Mat m) :
    besselJ b X =
      pfq [] [b] (-X) := by
  unfold besselJ
  rfl

/-- Each homogeneous term is symmetric in the two arguments. -/
theorem term₂_comm (A B : List ℂ) (X Y : Mat m) (k : ℕ) :
    term₂ A B X Y k = term₂ A B Y X k := by
  rw [term₂_def, term₂_def]
  apply Finset.sum_congr rfl
  intro κ _
  rw [mul_right_comm (weight _ _ _ κ)]

/-- Interchanging the arguments preserves the sum weight by weight. -/
theorem pfq₂_comm (A B : List ℂ) (X Y : Mat m) :
    pfq₂ A B X Y = pfq₂ A B Y X := by
  rw [pfq₂_def, pfq₂_def, funext (term₂_comm A B X Y)]

end SFMAT
