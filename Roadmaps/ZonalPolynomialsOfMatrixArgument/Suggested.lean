import Mathlib
import TauCeti.LinearAlgebra.Matrix.Hermitian.Congruence
import TauCeti.MeasureTheory.Measure.SelfAdjointMatrix.Basic
import TauCeti.RepresentationTheory.Compact.Haar

/-!
# Zonal polynomials of matrix argument: target signatures

**This file is not the roadmap.** The roadmap is `README.md`; this file states the headlines of
the roadmap that carry a Lean name, each with every conclusion the README attaches to it, with
`sorry` proofs and the definitions needed to state them. It is not an exhaustive acceptance test:
the other headlines of the README are targets of the same standing, stated in prose.

The field is a variable `𝕜` with `[RCLike 𝕜]`, so every statement covers real symmetric
(`𝕜 = ℝ`, `θ = 1/2`, Jack parameter `α = 2`) and complex Hermitian (`𝕜 = ℂ`, `θ = 1`, `α = 1`)
matrices at once. The compact group is `Matrix.unitaryGroup (Fin m) 𝕜` (the orthogonal group
for `𝕜 = ℝ`) with Tau Ceti's normalized Haar measure `TauCeti.haarProb`, acting by Tau Ceti's
`Matrix.UnitaryGroup.selfAdjointConj`.

The carrier, constants, generalized powers and measures in the first section are verbatim
copies of definitions of the companion roadmap GammaBetaAndLaplaceIntegralsOnMatrixCones, which
owns them; each docstring names the section.

Partitions with at most `m` parts are antitone vectors `κ : Fin m → ℕ`. Jack polynomials have
no Lean carrier at the pinned libraries; `IsJackPoly` characterizes the monic Jack polynomial
`P_κ^(α)` in `m` variables by symmetry, homogeneity, its leading coefficient, dominance
triangularity and the eigen-equation of the second-order operator `D_α`.

Every theorem is a target with a `sorry` proof.
-/

noncomputable section

open MeasureTheory Matrix Complex
open scoped ENNReal ComplexOrder MatrixOrder TauCeti.SelfAdjointMatrix

namespace TauCetiRoadmap.ZonalPolynomialsOfMatrixArgument

/-! ## Copies of definitions of GammaBetaAndLaplaceIntegralsOnMatrixCones -/

/-- The real vector space of `m × m` self-adjoint matrices over `𝕜`. Owned by
GammaBetaAndLaplaceIntegralsOnMatrixCones (Conventions); copied verbatim. -/
abbrev Herm (𝕜 : Type*) [RCLike 𝕜] (m : ℕ) : Type _ :=
  selfAdjoint.submodule ℝ (Matrix (Fin m) (Fin m) 𝕜)

/-- Finite-dimensionality of the carrier. Owned by GammaBetaAndLaplaceIntegralsOnMatrixCones
(Conventions); copied verbatim. -/
instance hermFiniteDimensional {𝕜 : Type*} [RCLike 𝕜] {m : ℕ} :
    FiniteDimensional ℝ (Herm 𝕜 m) :=
  FiniteDimensional.finiteDimensional_submodule _

/-- `θ = d / 2`, where `d = dim_ℝ 𝕜`. Owned by GammaBetaAndLaplaceIntegralsOnMatrixCones
(Conventions); copied verbatim. -/
def theta (𝕜 : Type*) [RCLike 𝕜] : ℝ := (Module.finrank ℝ 𝕜 : ℝ) / 2

/-- The real dimension `n = m + θ m (m − 1)` of `Herm 𝕜 m`. Owned by
GammaBetaAndLaplaceIntegralsOnMatrixCones (Conventions); copied verbatim. -/
def coneDim (𝕜 : Type*) [RCLike 𝕜] (m : ℕ) : ℝ := m + theta 𝕜 * m * (m - 1)

/-- The exponent `h = 1 + θ (m − 1)`. Owned by GammaBetaAndLaplaceIntegralsOnMatrixCones
(Conventions); copied verbatim. -/
def dimDivRank (𝕜 : Type*) [RCLike 𝕜] (m : ℕ) : ℝ := 1 + theta 𝕜 * (m - 1)

/-- The identity matrix as an element of `Herm 𝕜 m`. Owned by
GammaBetaAndLaplaceIntegralsOnMatrixCones (Conventions); copied verbatim. -/
def idH (𝕜 : Type*) [RCLike 𝕜] (m : ℕ) : Herm 𝕜 m :=
  ⟨1, (Matrix.isHermitian_one : (1 : Matrix (Fin m) (Fin m) 𝕜).IsHermitian)⟩

/-- The open cone of positive definite matrices. Owned by
GammaBetaAndLaplaceIntegralsOnMatrixCones (Conventions); copied verbatim. -/
def posCone (𝕜 : Type*) [RCLike 𝕜] (m : ℕ) : Set (Herm 𝕜 m) :=
  {X | (X : Matrix (Fin m) (Fin m) 𝕜).PosDef}

/-- The open matrix interval `0 < U < X`. Owned by GammaBetaAndLaplaceIntegralsOnMatrixCones
(Conventions); copied verbatim. -/
def coneInterval {𝕜 : Type*} [RCLike 𝕜] {m : ℕ} (X : Herm 𝕜 m) : Set (Herm 𝕜 m) :=
  {U | U ∈ posCone 𝕜 m ∧ X - U ∈ posCone 𝕜 m}

/-- The determinant `Δ(X)`. Owned by GammaBetaAndLaplaceIntegralsOnMatrixCones (Conventions);
copied verbatim. -/
def hdet {𝕜 : Type*} [RCLike 𝕜] {m : ℕ} (X : Herm 𝕜 m) : ℝ :=
  RCLike.re (X : Matrix (Fin m) (Fin m) 𝕜).det

/-- The leading principal minor of order `k`. Owned by GammaBetaAndLaplaceIntegralsOnMatrixCones
§1.3; copied verbatim. -/
def leadingMinor {𝕜 : Type*} [RCLike 𝕜] {m : ℕ} (X : Herm 𝕜 m) (k : Fin (m + 1)) : ℝ :=
  RCLike.re ((X : Matrix (Fin m) (Fin m) 𝕜).submatrix (Fin.castLE k.is_le)
    (Fin.castLE k.is_le)).det

/-- The generalized power `Δ_s(X)`. Owned by GammaBetaAndLaplaceIntegralsOnMatrixCones §1.3;
copied verbatim. -/
def vectorPower {𝕜 : Type*} [RCLike 𝕜] {m : ℕ} (s : Fin m → ℂ) (X : Herm 𝕜 m) : ℂ :=
  Complex.exp (∑ j : Fin m, s j *
    ((Real.log (leadingMinor X j.succ) - Real.log (leadingMinor X j.castSucc) : ℝ) : ℂ))

/-- The scalar power `Δ(X)^a`. Owned by GammaBetaAndLaplaceIntegralsOnMatrixCones
(Conventions); copied verbatim. -/
def detPow {𝕜 : Type*} [RCLike 𝕜] {m : ℕ} (X : Herm 𝕜 m) (a : ℂ) : ℂ :=
  Complex.exp (a * (Real.log (hdet X) : ℂ))

/-- The real trace pairing `⟨S, X⟩ = Re tr(S X)`. Owned by
GammaBetaAndLaplaceIntegralsOnMatrixCones (Conventions); copied verbatim. -/
def pairing {𝕜 : Type*} [RCLike 𝕜] {m : ℕ} (S X : Herm 𝕜 m) : ℝ :=
  RCLike.re ((S : Matrix (Fin m) (Fin m) 𝕜) * X).trace

/-- `etr(−X) = exp(−tr X)`. Owned by GammaBetaAndLaplaceIntegralsOnMatrixCones (Conventions);
copied verbatim. -/
def etr {𝕜 : Type*} [RCLike 𝕜] {m : ℕ} (X : Herm 𝕜 m) : ℝ :=
  Real.exp (-RCLike.re (X : Matrix (Fin m) (Fin m) 𝕜).trace)

/-- Coordinate Lebesgue measure `dX`. Owned by GammaBetaAndLaplaceIntegralsOnMatrixCones §2.1;
copied verbatim. -/
def coordVolume (𝕜 : Type*) [RCLike 𝕜] [MeasurableSpace 𝕜] [BorelSpace 𝕜] (m : ℕ) :
    Measure (Herm 𝕜 m) :=
  ENNReal.ofReal (2 ^ (-(coneDim 𝕜 m - m) / 2)) • volume

/-- The invariant measure `d_*X = Δ(X)^(−h) dX` on the cone. Owned by
GammaBetaAndLaplaceIntegralsOnMatrixCones §2.1; copied verbatim. -/
def invMeasure (𝕜 : Type*) [RCLike 𝕜] [MeasurableSpace 𝕜] [BorelSpace 𝕜] (m : ℕ) :
    Measure (Herm 𝕜 m) :=
  ((coordVolume 𝕜 m).restrict (posCone 𝕜 m)).withDensity
    fun X => ENNReal.ofReal (hdet X ^ (-dimDivRank 𝕜 m))

/-- Inversion of a self-adjoint matrix. Owned by GammaBetaAndLaplaceIntegralsOnMatrixCones
(Conventions); copied verbatim. -/
def hermInv {𝕜 : Type*} [RCLike 𝕜] {m : ℕ} (X : Herm 𝕜 m) : Herm 𝕜 m :=
  ⟨(X : Matrix (Fin m) (Fin m) 𝕜)⁻¹, Matrix.IsHermitian.inv X.2⟩

/-- The cone gamma function `Γ_m(s)`. Owned by GammaBetaAndLaplaceIntegralsOnMatrixCones §3.1;
copied verbatim. -/
def coneGammaVec (𝕜 : Type*) [RCLike 𝕜] (m : ℕ) (s : Fin m → ℂ) : ℂ :=
  ((Real.pi ^ ((coneDim 𝕜 m - m) / 2) : ℝ) : ℂ) *
    ∏ j : Fin m, Complex.Gamma (s j - (theta 𝕜 * (j : ℕ) : ℝ))

/-- The scalar cone gamma function `Γ_m(a)`. Owned by GammaBetaAndLaplaceIntegralsOnMatrixCones
§3.1; copied verbatim. -/
def coneGamma (𝕜 : Type*) [RCLike 𝕜] (m : ℕ) (a : ℂ) : ℂ := coneGammaVec 𝕜 m fun _ => a

/-! ## Owned definitions: matrix side -/

variable {𝕜 : Type*} [RCLike 𝕜] {m : ℕ}

/-- The symmetrized product `X^(1/2) Y X^(1/2)`, read as the matrix argument of `X Y`. -/
def sqrtConj (X Y : Herm 𝕜 m) : Herm 𝕜 m :=
  Matrix.selfAdjointConjugate ℝ (CFC.sqrt (X : Matrix (Fin m) (Fin m) 𝕜)) Y

/-- The next part `κ_(j+1)` of a partition coded as a vector, with `κ_(m+1) = 0`. -/
def nextPart (κ : Fin m → ℕ) (j : Fin m) : ℕ :=
  if h : (j : ℕ) + 1 < m then κ ⟨(j : ℕ) + 1, h⟩ else 0

/-- The polynomial generalized power `Δ_κ(X) = ∏ⱼ Δⱼ(X)^(κⱼ − κⱼ₊₁)`, defined on every
self-adjoint `X` as a product of leading minors with natural exponents. -/
def minorPower (κ : Fin m → ℕ) (X : Herm 𝕜 m) : ℝ :=
  ∏ j : Fin m, leadingMinor X j.succ ^ (κ j - nextPart κ j)

/-- Invariance of a function on `Herm 𝕜 m` under unitary conjugation. -/
def IsKInvariant (f : Herm 𝕜 m → ℝ) : Prop :=
  ∀ (U : Matrix.unitaryGroup (Fin m) 𝕜) (X : Herm 𝕜 m),
    f (Matrix.UnitaryGroup.selfAdjointConj U X) = f X

/-- The vector `ρ` with `ρⱼ = θ (j − (m + 1)/2)` for one-based `j`, written zero-based. -/
def rhoVec (𝕜 : Type*) [RCLike 𝕜] (m : ℕ) : Fin m → ℂ :=
  fun j => ((theta 𝕜 * ((j : ℕ) - ((m : ℝ) - 1) / 2) : ℝ) : ℂ)

/-- The partitions of `k` with at most `m` parts, as antitone vectors. -/
def shapes (m k : ℕ) : Finset (Fin m → ℕ) :=
  (Fintype.piFinset fun _ => Finset.range (k + 1)).filter
    fun κ => (∀ i j : Fin m, i ≤ j → κ j ≤ κ i) ∧ ∑ i, κ i = k

/-- The partitions of size at most `k` with at most `m` parts. -/
def shapesUpTo (m k : ℕ) : Finset (Fin m → ℕ) :=
  (Finset.range (k + 1)).biUnion (shapes m)

/-- The number of nonzero parts `ℓ(κ)`. -/
def partLength (κ : Fin m → ℕ) : ℕ :=
  (Finset.univ.filter fun i => κ i ≠ 0).card

/-- The real space of homogeneous polynomial functions of degree `k` on `Herm 𝕜 m`: the
restrictions to the diagonal of real multilinear forms in `k` arguments. -/
def homogPoly (𝕜 : Type*) [RCLike 𝕜] (m k : ℕ) : Submodule ℝ (Herm 𝕜 m → ℝ) :=
  LinearMap.range
    { toFun := fun L : MultilinearMap ℝ (fun _ : Fin k => Herm 𝕜 m) ℝ => fun X => L fun _ => X
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }

/-- The span `P_κ` of the congruence translates `X ↦ Δ_κ(g X gᴴ)`, `g` invertible. -/
def sphericalSpace (𝕜 : Type*) [RCLike 𝕜] (κ : Fin m → ℕ) : Submodule ℝ (Herm 𝕜 m → ℝ) :=
  Submodule.span ℝ (Set.range fun g : Matrix.GeneralLinearGroup (Fin m) 𝕜 =>
    fun X : Herm 𝕜 m => minorPower κ (Matrix.selfAdjointConjugate ℝ (g : Matrix (Fin m) (Fin m) 𝕜) X))

/-! ## Owned definitions: hooks, Jack polynomials and constants -/

/-- The leg length of the box `(i, j)` of `κ` (zero-based): the number of rows below `i` that
reach column `j`. -/
def legLen {n : ℕ} (κ : Fin n → ℕ) (i : Fin n) (j : ℕ) : ℕ :=
  (Finset.univ.filter fun i' => i < i' ∧ j < κ i').card

/-- The hook product `c_κ(α) = ∏ (α a + l + 1)` of JackIntegralTransforms §1.1a, for a partition
coded as a vector. -/
def hookUpper {n : ℕ} (α : ℝ) (κ : Fin n → ℕ) : ℝ :=
  ∏ i, ∏ j ∈ Finset.range (κ i), (α * ((κ i - j - 1 : ℕ) : ℝ) + legLen κ i j + 1)

/-- The hook product `c′_κ(α) = ∏ (α (a + 1) + l)` of JackIntegralTransforms §1.1a, for a
partition coded as a vector. -/
def hookLower {n : ℕ} (α : ℝ) (κ : Fin n → ℕ) : ℝ :=
  ∏ i, ∏ j ∈ Finset.range (κ i), (α * (((κ i - j - 1 : ℕ) : ℝ) + 1) + legLen κ i j)

/-- The Jack parameter `α = 1/θ` of the field: `2` for `ℝ`, `1` for `ℂ`. -/
def jackParam (𝕜 : Type*) [RCLike 𝕜] : ℝ := 1 / theta 𝕜

/-- The value `C_κ(I_m) = α^k k! ∏_(i,j) (m + α j − i) / (c_κ(α) c′_κ(α))`, zero-based boxes. -/
def zonalAtOne {n : ℕ} (α : ℝ) (κ : Fin n → ℕ) : ℝ :=
  α ^ (∑ i, κ i) * (∑ i, κ i).factorial *
    (∏ i, ∏ j ∈ Finset.range (κ i), ((n : ℝ) + α * j - (i : ℕ))) /
      (hookUpper α κ * hookLower α κ)

/-- The generalized shifted factorial `[a]_κ = ∏ᵢ ∏_(j < κᵢ) (a − θ i + j)`, zero-based `i`. -/
def shiftedFactorial {n : ℕ} (θ : ℝ) (a : ℂ) (κ : Fin n → ℕ) : ℂ :=
  ∏ i, ∏ j ∈ Finset.range (κ i), (a - ((θ * (i : ℕ) : ℝ) : ℂ) + j)

/-- The sum of the `j` largest entries of a vector. -/
def topSum (v : Fin m → ℕ) (j : ℕ) : ℕ :=
  ((Finset.univ : Finset (Fin m)).powersetCard j).sup fun s => ∑ i ∈ s, v i

/-- The eigenvalue `Σᵢ κᵢ (κᵢ − 1 + 2θ (m − 1 − i))` of `D_α`, zero-based `i`, `θ = 1/α`. -/
def jackEigenvalue (θ : ℝ) (κ : Fin m → ℕ) : ℝ :=
  ∑ i, (κ i : ℝ) * ((κ i : ℝ) - 1 + 2 * θ * ((m : ℝ) - 1 - (i : ℕ)))

/-- The eigen-equation `D_α p = e p` for
`D_α = Σᵢ xᵢ² ∂ᵢ² + 2θ Σ_(i ≠ j) xᵢ² ∂ᵢ / (xᵢ − xⱼ)`, in the fraction field. -/
def JackEigenEq (θ e : ℝ) (p : MvPolynomial (Fin m) ℝ) : Prop :=
  let ι := algebraMap (MvPolynomial (Fin m) ℝ) (FractionRing (MvPolynomial (Fin m) ℝ))
  ι (∑ i, MvPolynomial.X i ^ 2 * MvPolynomial.pderiv i (MvPolynomial.pderiv i p)) +
      ι (MvPolynomial.C (2 * θ)) * ∑ i, ∑ j ∈ Finset.univ.erase i,
        ι (MvPolynomial.X i ^ 2 * MvPolynomial.pderiv i p) /
          ι (MvPolynomial.X i - MvPolynomial.X j) =
    ι (MvPolynomial.C e * p)

/-- `p` is the monic Jack polynomial `P_κ^(α)` in `m` variables: symmetric, homogeneous of degree
`|κ|`, with coefficient `1` at `x^κ`, every exponent in its support dominated by `κ`, and
`D_α p = e_κ p` with `θ = 1/α`. -/
def IsJackPoly (α : ℝ) (κ : Fin m → ℕ) (p : MvPolynomial (Fin m) ℝ) : Prop :=
  p.IsSymmetric ∧ p.IsHomogeneous (∑ i, κ i) ∧
    p.coeff (Finsupp.equivFunOnFinite.symm κ) = 1 ∧
    (∀ d ∈ p.support, ∀ j, topSum (⇑d) j ≤ topSum κ j) ∧
    JackEigenEq (1 / α) (jackEigenvalue (1 / α) κ) p

/-- The partitions `μ` with at most `m` parts that interlace `κ`: `κᵢ₊₁ ≤ μᵢ ≤ κᵢ`, so that
`κ / μ` is a horizontal strip. -/
def interlacing (κ : Fin (m + 1) → ℕ) : Finset (Fin m → ℕ) :=
  Fintype.piFinset fun i => Finset.Icc (κ i.succ) (κ i.castSucc)

/-- The column length `κ′_j` (zero-based column `j`). -/
def colLen {n : ℕ} (κ : Fin n → ℕ) (j : ℕ) : ℕ :=
  (Finset.univ.filter fun i => j < κ i).card

/-- The hook factor of Koev–Edelman (3.9) at the box `(i, j)` of `ν`: the upper hook
`l + α (a + 1)` when `same j` holds, the lower hook `l + 1 + α a` otherwise. -/
def stripHook {n : ℕ} (α : ℝ) (same : ℕ → Bool) (ν : Fin n → ℕ) (i : Fin n) (j : ℕ) : ℝ :=
  if same j then legLen ν i j + α * (((ν i - j - 1 : ℕ) : ℝ) + 1)
  else legLen ν i j + 1 + α * ((ν i - j - 1 : ℕ) : ℝ)

/-- The branching coefficient `β_κμ` of Koev–Edelman (3.9) for the `J` normalization: the
product over the boxes of `κ` divided by the product over the boxes of `μ`, with the upper hook
in the columns where `κ′_j = μ′_j`. -/
def branchCoeff (α : ℝ) (κ : Fin (m + 1) → ℕ) (μ : Fin m → ℕ) : ℝ :=
  let same : ℕ → Bool := fun j => colLen κ j == colLen μ j
  (∏ i, ∏ j ∈ Finset.range (κ i), stripHook α same κ i j) /
    ∏ i, ∏ j ∈ Finset.range (μ i), stripHook α same μ i j

/-- The coefficient of the branching rule in the `C` normalization:
`(α^|κ| |κ|! / (c_κ c′_κ)) β_κμ (c_μ c′_μ) / (α^|μ| |μ|!)`. -/
def zonalBranchCoeff (α : ℝ) (κ : Fin (m + 1) → ℕ) (μ : Fin m → ℕ) : ℝ :=
  α ^ (∑ i, κ i) * (∑ i, κ i).factorial / (hookUpper α κ * hookLower α κ) *
    branchCoeff α κ μ * (hookUpper α μ * hookLower α μ) / (α ^ (∑ i, μ i) * (∑ i, μ i).factorial)

/-! ## Owned definitions: compact averages and the cone transform -/

section Haar

variable [MeasurableSpace 𝕜] [BorelSpace 𝕜]

/-- The spherical function `φ_s(X) = ∫_K Δ_s(k X kᴴ) dk`. -/
def sphericalMean (s : Fin m → ℂ) (X : Herm 𝕜 m) : ℂ :=
  ∫ U, vectorPower s (Matrix.UnitaryGroup.selfAdjointConj U X)
    ∂TauCeti.haarProb (Matrix.unitaryGroup (Fin m) 𝕜)

/-- The spherical polynomial `Φ_κ(X) = ∫_K Δ_κ(k X kᴴ) dk`, on all of `Herm 𝕜 m`. -/
def sphericalPoly (κ : Fin m → ℕ) (X : Herm 𝕜 m) : ℝ :=
  ∫ U, minorPower κ (Matrix.UnitaryGroup.selfAdjointConj U X)
    ∂TauCeti.haarProb (Matrix.unitaryGroup (Fin m) 𝕜)

/-- The zonal polynomial `C_κ(X) = C_κ(I) Φ_κ(X)` at `α = 1/θ`. -/
def zonal (𝕜 : Type*) [RCLike 𝕜] [MeasurableSpace 𝕜] [BorelSpace 𝕜] (κ : Fin m → ℕ)
    (X : Herm 𝕜 m) : ℝ :=
  zonalAtOne (jackParam 𝕜) κ * sphericalPoly κ X

/-- Continuous, unitarily invariant functions with compact support inside the open cone. -/
def RadialCompact (f : Herm 𝕜 m → ℂ) : Prop :=
  Continuous f ∧ HasCompactSupport f ∧ tsupport f ⊆ posCone 𝕜 m ∧
    ∀ (U : Matrix.unitaryGroup (Fin m) 𝕜) (X : Herm 𝕜 m),
      f (Matrix.UnitaryGroup.selfAdjointConj U X) = f X

/-- The convolution `(f * g)(X) = ∫ f(Y) g(Y^(−1/2) X Y^(−1/2)) d_*Y` on the cone. -/
def radialConv (f g : Herm 𝕜 m → ℂ) (X : Herm 𝕜 m) : ℂ :=
  ∫ Y, f Y * g (sqrtConj (hermInv Y) X) ∂invMeasure 𝕜 m

/-- The spherical transform `f̂(s) = ∫ f(X) φ_s(X⁻¹) d_*X`. -/
def sphTransform (f : Herm 𝕜 m → ℂ) (s : Fin m → ℂ) : ℂ :=
  ∫ X, f X * sphericalMean s (hermInv X) ∂invMeasure 𝕜 m

/-! ## Layer 1: generalized powers and spherical functions -/

/-- At natural exponents the generalized power on the cone is the polynomial `Δ_κ` (§1.1). -/
theorem vectorPower_natCast_eq_minorPower {κ : Fin m → ℕ} (hκ : Antitone κ) {X : Herm 𝕜 m}
    (hX : X ∈ posCone 𝕜 m) :
    vectorPower (fun j => (κ j : ℂ)) X = (minorPower κ X : ℂ) := by
  sorry

/-- The product formula `∫_K φ_s(X^(1/2) k Y kᴴ X^(1/2)) dk = φ_s(X) φ_s(Y)` (§1.2). -/
theorem integral_sphericalMean_sqrtConj (s : Fin m → ℂ) {X Y : Herm 𝕜 m}
    (hX : X ∈ posCone 𝕜 m) (hY : Y ∈ posCone 𝕜 m) :
    ∫ U, sphericalMean s (sqrtConj X (Matrix.UnitaryGroup.selfAdjointConj U Y))
        ∂TauCeti.haarProb (Matrix.unitaryGroup (Fin m) 𝕜) =
      sphericalMean s X * sphericalMean s Y := by
  sorry

/-- `φ_s` depends on `s − ρ` only up to permutation (§1.3). -/
theorem sphericalMean_perm (σ : Equiv.Perm (Fin m)) (s : Fin m → ℂ) {X : Herm 𝕜 m}
    (hX : X ∈ posCone 𝕜 m) :
    sphericalMean (fun j => s (σ j) - rhoVec 𝕜 m (σ j) + rhoVec 𝕜 m j) X =
      sphericalMean s X := by
  sorry

/-! ## Layer 2: the spherical transform on the cone -/

/-- Convolution of radial compactly supported functions is commutative (§2.1). -/
theorem radialConv_comm {f g : Herm 𝕜 m → ℂ} (hf : RadialCompact f) (hg : RadialCompact g) :
    radialConv f g = radialConv g f := by
  sorry

/-- `φ_s * f = f̂(s) φ_s` (§2.2). -/
theorem radialConv_sphericalMean {f : Herm 𝕜 m → ℂ} (hf : RadialCompact f) (s : Fin m → ℂ)
    {X : Herm 𝕜 m} (hX : X ∈ posCone 𝕜 m) :
    radialConv (sphericalMean s) f X = sphTransform f s * sphericalMean s X := by
  sorry

/-- The spherical transform is multiplicative on convolutions (§2.2). -/
theorem sphTransform_radialConv {f g : Herm 𝕜 m → ℂ} (hf : RadialCompact f)
    (hg : RadialCompact g) (s : Fin m → ℂ) :
    sphTransform (radialConv f g) s = sphTransform f s * sphTransform g s := by
  sorry

/-- The transform of `exp(−tr X⁻¹)` is the cone gamma function (§2.3). -/
theorem sphTransform_etr_hermInv {s : Fin m → ℂ}
    (hs : ∀ j : Fin m, theta 𝕜 * (j : ℕ) < (s j).re) :
    sphTransform (fun X : Herm 𝕜 m => (etr (hermInv X) : ℂ)) s = coneGammaVec 𝕜 m s := by
  sorry

/-! ## Layer 3: spherical polynomials -/

/-- `Φ_κ` is a unitarily invariant homogeneous polynomial of degree `|κ|` with `Φ_κ(I) = 1`
(§3.1). -/
theorem sphericalPoly_mem_homogPoly {κ : Fin m → ℕ} (hκ : Antitone κ) :
    sphericalPoly (𝕜 := 𝕜) κ ∈ homogPoly 𝕜 m (∑ i, κ i) ∧
      IsKInvariant (sphericalPoly (𝕜 := 𝕜) κ) ∧ sphericalPoly κ (idH 𝕜 m) = 1 := by
  sorry

/-- The homogeneous polynomials of degree `k` are the independent sum of the spaces `P_κ`,
`|κ| = k` (§3.1). -/
theorem iSupIndep_sphericalSpace (k : ℕ) :
    iSupIndep (fun κ : shapes m k => sphericalSpace 𝕜 κ.1) ∧
      ⨆ κ : shapes m k, sphericalSpace 𝕜 κ.1 = homogPoly 𝕜 m k := by
  sorry

/-- The compact average of `p ∈ P_κ` is `p(I) Φ_κ` (§3.1). -/
theorem integral_sphericalSpace {κ : Fin m → ℕ} (hκ : Antitone κ) {p : Herm 𝕜 m → ℝ}
    (hp : p ∈ sphericalSpace 𝕜 κ) (X : Herm 𝕜 m) :
    ∫ U, p (Matrix.UnitaryGroup.selfAdjointConj U X)
        ∂TauCeti.haarProb (Matrix.unitaryGroup (Fin m) 𝕜) =
      p (idH 𝕜 m) * sphericalPoly κ X := by
  sorry

/-- The `Φ_κ`, `|κ| = k`, form a basis of the invariant homogeneous polynomials of degree `k`
(§3.2). -/
theorem sphericalPoly_basis (k : ℕ) :
    LinearIndependent ℝ (fun κ : shapes m k => sphericalPoly (𝕜 := 𝕜) κ.1) ∧
      ∀ f ∈ homogPoly 𝕜 m k, IsKInvariant f →
        f ∈ Submodule.span ℝ (Set.range fun κ : shapes m k => sphericalPoly (𝕜 := 𝕜) κ.1) := by
  sorry

/-- `|Φ_κ(X)| ≤ c^|κ|` when `−c I ≤ X ≤ c I` (§3.3). -/
theorem abs_sphericalPoly_le {κ : Fin m → ℕ} (hκ : Antitone κ) {X : Herm 𝕜 m} {c : ℝ}
    (h₁ : ((c • idH 𝕜 m - X : Herm 𝕜 m) : Matrix (Fin m) (Fin m) 𝕜).PosSemidef)
    (h₂ : ((c • idH 𝕜 m + X : Herm 𝕜 m) : Matrix (Fin m) (Fin m) 𝕜).PosSemidef) :
    |sphericalPoly κ X| ≤ c ^ (∑ i, κ i) := by
  sorry

/-! ## Layer 4: zonal polynomials -/

/-- For `α > 0` the characterization `IsJackPoly` has exactly one solution (§4.1). -/
theorem existsUnique_isJackPoly {α : ℝ} (hα : 0 < α) {κ : Fin m → ℕ} (hκ : Antitone κ) :
    ∃! p : MvPolynomial (Fin m) ℝ, IsJackPoly α κ p := by
  sorry

/-- On diagonal matrices `C_κ = (α^k k! / c′_κ(α)) P_κ^(α)` at `α = 1/θ` (§4.1). -/
theorem zonal_selfAdjointDiagonal {κ : Fin m → ℕ} (hκ : Antitone κ)
    {p : MvPolynomial (Fin m) ℝ} (hp : IsJackPoly (jackParam 𝕜) κ p) (x : Fin m → ℝ) :
    zonal 𝕜 κ (TauCeti.selfAdjointDiagonal (𝕜 := 𝕜) x) =
      jackParam 𝕜 ^ (∑ i, κ i) * (∑ i, κ i).factorial / hookLower (jackParam 𝕜) κ *
        MvPolynomial.eval x p := by
  sorry

/-- The trace normalization `Σ_(|κ| = k) C_κ(X) = (tr X)^k` on all of `Herm 𝕜 m` (§4.2). -/
theorem sum_zonal (k : ℕ) (X : Herm 𝕜 m) :
    ∑ κ ∈ shapes m k, zonal 𝕜 κ X = RCLike.re (X : Matrix (Fin m) (Fin m) 𝕜).trace ^ k := by
  sorry

/-- On positive semidefinite `X`, `C_κ(X) ≥ 0`, with equality exactly when
`rank X < ℓ(κ)` (§4.2). -/
theorem zonal_nonneg_and_eq_zero_iff {κ : Fin m → ℕ} (hκ : Antitone κ) {X : Herm 𝕜 m}
    (hX : (X : Matrix (Fin m) (Fin m) 𝕜).PosSemidef) :
    0 ≤ zonal 𝕜 κ X ∧ (zonal 𝕜 κ X = 0 ↔ (X : Matrix (Fin m) (Fin m) 𝕜).rank < partLength κ) := by
  sorry

/-- `(1 + α) C_(2)(X) = (tr X)² + α tr(X²)` (§4.3). -/
theorem zonal_two (X : Herm 𝕜 (m + 1)) :
    (1 + jackParam 𝕜) * zonal 𝕜 (Pi.single 0 2) X =
      RCLike.re (X : Matrix (Fin (m + 1)) (Fin (m + 1)) 𝕜).trace ^ 2 +
        jackParam 𝕜 * RCLike.re ((X : Matrix (Fin (m + 1)) (Fin (m + 1)) 𝕜) * X).trace := by
  sorry

/-- `(1 + α) C_(1,1)(X) = α ((tr X)² − tr(X²))` (§4.3). -/
theorem zonal_one_one (X : Herm 𝕜 (m + 2)) :
    (1 + jackParam 𝕜) * zonal 𝕜 (Pi.single 0 1 + Pi.single 1 1) X =
      jackParam 𝕜 * (RCLike.re (X : Matrix (Fin (m + 2)) (Fin (m + 2)) 𝕜).trace ^ 2 -
        RCLike.re ((X : Matrix (Fin (m + 2)) (Fin (m + 2)) 𝕜) * X).trace) := by
  sorry

/-- `C_κ(X^(1/2) Y X^(1/2)) = C_κ(Y^(1/2) X Y^(1/2))` for positive semidefinite `X`, `Y`
(§4.4). -/
theorem zonal_sqrtConj_comm (κ : Fin m → ℕ) {X Y : Herm 𝕜 m}
    (hX : (X : Matrix (Fin m) (Fin m) 𝕜).PosSemidef)
    (hY : (Y : Matrix (Fin m) (Fin m) 𝕜).PosSemidef) :
    zonal 𝕜 κ (sqrtConj X Y) = zonal 𝕜 κ (sqrtConj Y X) := by
  sorry

/-! ## Layer 5: integrals, binomial coefficients and series -/

/-- `∫_K C_κ(X^(1/2) k Y kᴴ X^(1/2)) dk = C_κ(X) C_κ(Y) / C_κ(I)` for positive semidefinite
`X` and every self-adjoint `Y` (§5.1). -/
theorem integral_zonal_sqrtConj {κ : Fin m → ℕ} (hκ : Antitone κ) {X : Herm 𝕜 m}
    (hX : (X : Matrix (Fin m) (Fin m) 𝕜).PosSemidef) (Y : Herm 𝕜 m) :
    ∫ U, zonal 𝕜 κ (sqrtConj X (Matrix.UnitaryGroup.selfAdjointConj U Y))
        ∂TauCeti.haarProb (Matrix.unitaryGroup (Fin m) 𝕜) =
      zonal 𝕜 κ X * zonal 𝕜 κ Y / zonalAtOne (jackParam 𝕜) κ := by
  sorry

/-- The generalized binomial coefficients exist and are unique (§5.2). -/
theorem existsUnique_binomialCoeff {κ : Fin m → ℕ} (hκ : Antitone κ) :
    ∃! c : (Fin m → ℕ) → ℝ, (∀ σ ∉ shapesUpTo m (∑ i, κ i), c σ = 0) ∧
      ∀ X : Herm 𝕜 m, sphericalPoly κ (idH 𝕜 m + X) =
        ∑ σ ∈ shapesUpTo m (∑ i, κ i), c σ * sphericalPoly σ X := by
  sorry

/-- Every family of generalized binomial coefficients has `c₀ = 1`, `c_κ = 1`, degree sums
`binom(k, j)`, and vanishes at partitions with more parts than `κ` (§5.2). -/
theorem binomialCoeff_spec {κ : Fin m → ℕ} (hκ : Antitone κ) {c : (Fin m → ℕ) → ℝ}
    (hc₀ : ∀ σ ∉ shapesUpTo m (∑ i, κ i), c σ = 0)
    (hc : ∀ X : Herm 𝕜 m, sphericalPoly κ (idH 𝕜 m + X) =
      ∑ σ ∈ shapesUpTo m (∑ i, κ i), c σ * sphericalPoly σ X) :
    c 0 = 1 ∧ c κ = 1 ∧
      (∀ j ≤ ∑ i, κ i, ∑ σ ∈ shapes m j, c σ = ((∑ i, κ i).choose j : ℝ)) ∧
      ∀ σ, partLength κ < partLength σ → c σ = 0 := by
  sorry

/-- The binomial series `Σ_κ [a]_κ C_κ(X) / |κ|! = Δ(I − X)^(−a)` for `−I < X < I` (§5.3). -/
theorem hasSum_binomial (a : ℂ) {X : Herm 𝕜 m} (h₁ : idH 𝕜 m - X ∈ posCone 𝕜 m)
    (h₂ : idH 𝕜 m + X ∈ posCone 𝕜 m) :
    HasSum (fun κ : {κ : Fin m → ℕ // Antitone κ} =>
        shiftedFactorial (theta 𝕜) a κ.1 * (zonal 𝕜 κ.1 X : ℂ) / ((∑ i, κ.1 i).factorial : ℂ))
      (detPow (idH 𝕜 m - X) (-a)) := by
  sorry

/-- The finite binomial expansion of `Δ(I − X)^N` for every self-adjoint `X` (§5.3). -/
theorem sum_binomial_neg_nat (N : ℕ) (X : Herm 𝕜 m) :
    ∑ κ ∈ shapesUpTo m (m * N), shiftedFactorial (theta 𝕜) (-(N : ℂ)) κ * (zonal 𝕜 κ X : ℂ) /
        ((∑ i, κ i).factorial : ℂ) =
      ((hdet (idH 𝕜 m - X) ^ N : ℝ) : ℂ) := by
  sorry

/-- The Laplace integral of a zonal polynomial with a free self-adjoint argument `Y` (§5.4). -/
theorem integral_exp_pairing_zonal {κ : Fin m → ℕ} (hκ : Antitone κ) {S : Herm 𝕜 m}
    (hS : S ∈ posCone 𝕜 m) {a : ℂ} (ha : theta 𝕜 * ((m : ℝ) - 1) < a.re) (Y : Herm 𝕜 m) :
    Integrable (fun X => (Real.exp (-pairing S X) : ℂ) * detPow X a *
        (zonal 𝕜 κ (sqrtConj X Y) : ℂ)) (invMeasure 𝕜 m) ∧
      ∫ X, (Real.exp (-pairing S X) : ℂ) * detPow X a * (zonal 𝕜 κ (sqrtConj X Y) : ℂ)
          ∂invMeasure 𝕜 m =
        shiftedFactorial (theta 𝕜) a κ * coneGamma 𝕜 m a * detPow S (-a) *
          (zonal 𝕜 κ (sqrtConj (hermInv S) Y) : ℂ) := by
  sorry

/-- The beta integral of a zonal polynomial with a free self-adjoint argument `Y` (§5.5). -/
theorem integral_beta_zonal {κ : Fin m → ℕ} (hκ : Antitone κ) {a b : ℂ}
    (ha : theta 𝕜 * ((m : ℝ) - 1) < a.re) (hb : theta 𝕜 * ((m : ℝ) - 1) < b.re)
    (Y : Herm 𝕜 m) :
    IntegrableOn (fun U => detPow U (a - dimDivRank 𝕜 m) *
        detPow (idH 𝕜 m - U) (b - dimDivRank 𝕜 m) * (zonal 𝕜 κ (sqrtConj U Y) : ℂ))
        (coneInterval (idH 𝕜 m)) (coordVolume 𝕜 m) ∧
      ∫ U in coneInterval (idH 𝕜 m), detPow U (a - dimDivRank 𝕜 m) *
          detPow (idH 𝕜 m - U) (b - dimDivRank 𝕜 m) * (zonal 𝕜 κ (sqrtConj U Y) : ℂ)
          ∂coordVolume 𝕜 m =
        coneGamma 𝕜 m a * coneGamma 𝕜 m b / coneGamma 𝕜 m (a + b) *
          (shiftedFactorial (theta 𝕜) a κ / shiftedFactorial (theta 𝕜) (a + b) κ) *
            (zonal 𝕜 κ Y : ℂ) := by
  sorry

/-! ## Layer 6: branching -/

/-- The Jack branching rule with the closed coefficients of Koev–Edelman, in the `J`
normalization `J_κ = c_κ(α) P_κ^(α)` (§6.1). -/
theorem jack_branching {α : ℝ} (hα : 0 < α) {κ : Fin (m + 1) → ℕ} (hκ : Antitone κ)
    {p : MvPolynomial (Fin (m + 1)) ℝ} (hp : IsJackPoly α κ p)
    {q : (Fin m → ℕ) → MvPolynomial (Fin m) ℝ} (hq : ∀ μ, Antitone μ → IsJackPoly α μ (q μ))
    (x : Fin (m + 1) → ℝ) :
    hookUpper α κ * MvPolynomial.eval x p =
      ∑ μ ∈ interlacing κ, hookUpper α μ * MvPolynomial.eval (fun i => x i.castSucc) (q μ) *
        x (Fin.last m) ^ (∑ i, κ i - ∑ i, μ i) * branchCoeff α κ μ := by
  sorry

/-- The branching rule for zonal polynomials of diagonal matrices (§6.2). -/
theorem zonal_branching {κ : Fin (m + 1) → ℕ} (hκ : Antitone κ) (x : Fin (m + 1) → ℝ) :
    zonal 𝕜 κ (TauCeti.selfAdjointDiagonal (𝕜 := 𝕜) x) =
      ∑ μ ∈ interlacing κ, zonalBranchCoeff (jackParam 𝕜) κ μ *
        zonal 𝕜 μ (TauCeti.selfAdjointDiagonal (𝕜 := 𝕜) fun i => x i.castSucc) *
          x (Fin.last m) ^ (∑ i, κ i - ∑ i, μ i) := by
  sorry

end Haar

end TauCetiRoadmap.ZonalPolynomialsOfMatrixArgument
