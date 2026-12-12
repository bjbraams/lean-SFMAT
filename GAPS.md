# Principal gaps in special functions of matrix argument

The [mathematical synopsis](SYNOPSIS.md) gives 91 entries in 15 sections and a
[reference guide](SYNOPSIS.md#reference-guide) to the [bibliography](SFMAT-bib.md).
The [coverage inventory](STRUCTURE.md) finds one covered entry, 73 partial matches
and 17 entries without a proved match. In 30 of the partial matches only the
scalar case is present. This catalogue selects **90 theorem families**. The
partition conventions of 5.3 are used throughout and require no separate target.

The main sequence goes from powers of principal minors to spherical and zonal
polynomials, then to the one- and two-argument series. The compact average in
6.2 turns a product argument into two separate spectra. The Laplace and beta
integrals in 6.5–6.6 explain why integration adds parameters to those series.
The [build plan](#build-plan) identifies independent starting points.

## Scope of the comparison

The sources are Mathlib `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`,
TauCeti `d91980bdc255e6e50506be147ad9bcb88eb9fcc0` and the sibling
`lean-DLMF/DLMF/` at `6f0bc49410a9759d879c784235b5f5af2c80f52a`.
Only completed proofs count. In particular the
[admission dependencies](STRUCTURE.md#admission-dependencies) rule out using
the matrix trace sum to certify an independent proof of itself via the
exponential expansion. DLMF is a comparison source. The current
[library configuration](lakefile.toml) imports Mathlib and TauCeti as dependencies.
A DLMF declaration named below does not by itself provide an import in SFMAT.

## How to read an entry

Each number agrees with the synopsis. The **Statement** gives the mathematical
family, including any parts needed to interpret the open claims. **Present**
identifies the proved cases and what remains, with source names relative to the
[conventions of the inventory](STRUCTURE.md#sources-and-conventions).
The **Lean shape** proposes one concrete declaration to start or anchor the
family. The **Route** identifies reductions and dependencies. **Size** estimates
the remaining family once its prerequisites are available. S denotes a short
derivation, M a substantial argument and L a development with several stages.
There are 13 small, 39 medium and 38 large families.

The signatures are schematic, uncompiled and in namespace `SFMAT`. They use
the local notation described in each section. Names for functions, predicates
and kernels are proposals. In particular the abbreviated names in the sketches
stand for the formulas in the mathematical statements. Each integral identity
requires absolute integrability in addition to the value. For example, use

```lean
open MeasureTheory Filter Topology Asymptotics
open scoped Real

namespace SFMAT

def Eval {E : Type*} [MeasurableSpace E] (μ : Measure E) (g : E → ℂ) (z : ℂ) : Prop :=
  Integrable g μ ∧ (∫ x, g x ∂μ) = z
```

For series prove `HasSum`, and for absolute convergence prove summability of
the norms before using a total sum. A formal truncation is defined by a
finite sum even when the infinite series diverges. No value returned by
division by zero, an out-of-domain inverse, or a failed integral or limit
is used to establish a formula.

Fix a positive integer $m$ and the real, complex or quaternionic matrix model.
Set $d=\dim_{\mathbb R}\mathbb F$, $\theta=d/2$, $n=m+\theta m(m-1)$,
$h=n/m$, $r=h-1$ and $\alpha=1/\theta$. In polynomial results for arbitrary
$\alpha>0$, set $\theta=1/\alpha$. Shape indices are zero-based in the sketches
and one-based in the mathematics. A complex power of a positive real uses its
real logarithm. `Good a` means $r<\Re a$ and always refers to the current cone.

After the model has been fixed, the sketches use the following common variables.
The ambient type `V` and the constants `θ`, `r`, `h`, `α` and `I` are determined
by that model except when a Jack parameter is explicitly varied. The argument
`Z` of 4.1 belongs to the complexification of `V`. Coercions of real quantities
to complex values and parameters inferable from the model are left implicit. The regularity convention
of 7.1 applies to every hypergeometric series below. The integral defining $\Psi$
has its own parameter domain in 10.3.

```lean
variable {m : ℕ} [NeZero m] {k : ℕ}
variable {Z : Complexification V} {X Y S T C H : V} {f g : V → ℂ}
variable {a b c s u ν : ℂ} {a₀ b₀ c₀ t : ℝ} {A B : List ℂ}
```

## Index

* [1. Positive matrices and homogeneous spaces](#1-positive-matrices-and-homogeneous-spaces) (6)
* [2. Integration on matrix spaces](#2-integration-on-matrix-spaces) (5)
* [3. Gamma, beta and Riesz integrals](#3-gamma-beta-and-riesz-integrals) (7)
* [4. Laplace transforms and fractional integration](#4-laplace-transforms-and-fractional-integration) (6)
* [5. Spherical functions and zonal polynomials](#5-spherical-functions-and-zonal-polynomials) (7)
* [6. Polynomial identities and integral formulas](#6-polynomial-identities-and-integral-formulas) (6)
* [7. Hypergeometric series](#7-hypergeometric-series) (6)
* [8. Integral transforms of the series](#8-integral-transforms-of-the-series) (4)
* [9. The Gauss function](#9-the-gauss-function) (5)
* [10. Confluent functions](#10-confluent-functions) (5)
* [11. Bessel functions and matrix convolutions](#11-bessel-functions-and-matrix-convolutions) (9)
* [12. Hankel transforms and Laguerre polynomials](#12-hankel-transforms-and-laguerre-polynomials) (7)
* [13. Unitary integrals and determinants](#13-unitary-integrals-and-determinants) (4)
* [14. Matrix distributions and latent roots](#14-matrix-distributions-and-latent-roots) (7)
* [15. Evaluation and asymptotic formulas](#15-evaluation-and-asymptotic-formulas) (6)
* [Build plan](#build-plan)

## 1. Positive matrices and homogeneous spaces

[Synopsis](SYNOPSIS.md#1-positive-matrices-and-homogeneous-spaces) · [Coverage](STRUCTURE.md#1-positive-matrices-and-homogeneous-spaces)

**Definitions needed.**

Use the three classical matrix models independently. `Herm 𝔽 m` is the real space of
self-adjoint square matrices, `V` its abbreviation, `I` its identity, `Ω` the positive cone
and `ClosedCone` its closure as a subtype. `PD` and `PSD` denote the two positivity
predicates. In particular, `PD (Y-X)` expresses the strict interval condition. Use `tr` and
`pair` for the real trace and trace pairing, `Δ : V → ℝ` for the spectral determinant and
`δ : V → ℂ` for its complex cast. `eig` lists the eigenvalues in decreasing order. Define
`sand X Y` by $X^{1/2}YX^{1/2}$, `inv` by matrix inversion and `sq` by squaring. For `g : G`,
`act g` is congruence, `rotate` its restriction to `K`, and `inclusion` the compact subgroup
embedding. `Lower` has positive real diagonal, `lowerGram t` is $tt^*$ for a triangular
factor, and `lowerAct` is its congruence. `power s` uses the leading minors and
`quadraticRep` the Jordan product. The quaternionic model uses the Moore determinant.

### 1.1. Matrix cones.

**Statement.** Fix $m\ge1$ and $\mathbb F=\mathbb R,\mathbb C$
or $\mathbb H$. Put $d=\dim_{\mathbb R}\mathbb F$, $\theta=d/2$ and
$V=\mathrm{Herm}_m(\mathbb F)$. Write $I$ for the identity,
$\Omega=\{X\in V:X>0\}$ and $X<Y$ for $Y-X\in\Omega$. The constants
$$
n=\dim_{\mathbb R}V=m+\theta m(m-1),\qquad
h=n/m=1+\theta(m-1),\qquad r=h-1
$$
occur in the volume element and in convergence conditions. In the
real case $h=(m+1)/2$, in the complex case $h=m$, and in the
quaternionic case $h=2m-1$.

**Lean shape.**

```lean
theorem finrank_hermitian_quaternion :
    Module.finrank ℝ (Herm ℍ m) = m * (2 * m - 1) := by sorry
```

**Present.** TauCeti's `finrank_symmetricMatrix` and `finrank_hermitianMatrix` give $m(m+1)/2$ and
$m^2$ in the two `Basic` files for symmetric and Hermitian measures. Mathlib supplies
`Matrix.PosDef` and `Matrix.PosSemidef`. DLMF uses `SymMatrix`, `posDefCone` and
`matrixInterval`. The quaternionic dimension and the uniform formulation remain.

**Route.** Use a real linear equivalence with one real coordinate per diagonal entry and four per
strict lower entry. Count the pairs with the triangular enumeration of 2.1. Isolate $m=1$
before natural subtraction.

**Size.** M.

### 1.2. Spectral calculus.

**Statement.** Write $K=U_m(\mathbb F)$ for $O(m)$,
$U(m)$ or the compact symplectic group $Sp(m)$. Every $X\in V$ is
$k\,\mathrm{diag}(x_1,\ldots,x_m)k^*$ with $k\in K$ and real $x_i$.
Put $\Delta(X)=\prod_i x_i$, the Moore determinant in the quaternionic
case. Write $\mathrm{tr}$ for the real part of the trace on matrices over
$\mathbb F$, extended complex linearly on complexification, and
$\mathrm{etr}(X)=\exp(\mathrm{tr}\,X)$. The pairing
$\langle X,Y\rangle=\mathrm{tr}(XY)$ is Euclidean. The closed cone
$\overline\Omega$ is self-dual for this pairing.

**Lean shape.**

```lean
theorem posSemidefinite_iff_pair_nonneg :
    PSD X ↔ ∀ Y : V, PSD Y → 0 ≤ pair X Y := by sorry
```

**Present.** Mathlib `Analysis.Matrix.Spectrum` proves `Matrix.IsHermitian.spectral_theorem`,
`det_eq_prod_eigenvalues` and `trace_eq_sum_eigenvalues` over real and complex scalars.
TauCeti's `inner_eq_trace_mul` and `inner_eq_re_trace_mul` give the trace pairings.
`closure_posDefMatrix` identifies the real closure. This leaves the Moore determinant,
quaternionic spectral theorem and full cone duality.

**Route.** Test against $vv^*$ for necessity of the quadratic inequalities. For the other direction
use a square root and cyclicity of the real trace. For the quaternionic spectral theorem
use the complex realization with paired eigenspaces, taking each pair once in the
determinant.

**Size.** L.

### 1.3. Congruence and the symmetric space.

**Statement.** The action $X\mapsto gXg^*$
of $G=GL_m(\mathbb F)$ is transitive on $\Omega$ with stabilizer $K$
at $I$. Thus $G/K\simeq\Omega$ via $gK\mapsto gg^*$. The invariant
metric at $X$ is
$\mathrm{tr}(X^{-1}UX^{-1}W)$ on tangent vectors $U,W$.
Inversion is the symmetry at $I$. The geodesic from $X$ to $Y$ is
$X^{1/2}(X^{-1/2}YX^{-1/2})^tX^{1/2}$, $0\le t\le1$.

**Lean shape.**

```lean
theorem congr_orbit_eq_iff (g g' : G) :
    act g I = act g' I ↔ ∃ k : K, g' = g * inclusion k := by sorry
```

**Present.** TauCeti `LinearAlgebra.Matrix.Cholesky.Basic` gives the real orbit factorization
`cholesky_mul_transpose`, and `posDef_symmetricCongruence_iff` describes the action.
Mathlib's `mem_unitaryGroup_iff` supplies the stabilizer condition. The symmetric-space
identification with its metric, symmetries and geodesics remains.

**Route.** Use the polar representative $X^{1/2}$ for surjectivity and cancel $g$ to identify the
stabilizer. Transport the metric from the trace product. Verify the geodesic equation
first at the identity, then use congruence invariance.

**Size.** L.

### 1.4. Jordan formulation.

**Statement.** With $X\circ Y=(XY+YX)/2$, $V$ is a
Euclidean Jordan algebra. Its quadratic representation
$P(X)=2L_X^2-L_{X^2}$, where $L_XY=X\circ Y$, satisfies
$P(X)Y=XYX$ and $\Delta(P(X)Y)=\Delta(X)^2\Delta(Y)$.
The cone is the interior of the set of squares. In a simple Euclidean
Jordan algebra the corresponding cone is homogeneous and self-dual,
and conversely every irreducible symmetric cone arises this way.
Rank replaces matrix size and the common dimension of the off-diagonal
Peirce spaces replaces $d$.

**Lean shape.**

```lean
theorem det_quadraticRep (X Y : V) :
    Δ (quadraticRep X Y) = Δ X ^ 2 * Δ Y := by sorry
```

**Present.** For real invertible symmetric factors, `det_symmetricCongruence_apply` gives the
quadratic determinant law in congruence form. Mathlib's `CFC.sqrt_mul_sqrt_self`
supplies positive square roots. The Euclidean Jordan structure, Peirce spaces and
symmetric-cone correspondence are missing.

**Route.** Expand the Jordan product before using associativity of the ambient matrices. Prove the
determinant identity for invertible factors by congruence, then by continuity. The
abstract converse requires constructing a Jordan product from the Lie algebra of a
homogeneous self-dual cone, a separate target beyond the matrix calculation.

**Size.** L.

### 1.5. Product arguments.

**Statement.** For $X\ge0$, $Y\in V$, a spectral function
$f(XY)$ means $f(X^{1/2}YX^{1/2})$. If both factors are nonnegative
this also equals $f(Y^{1/2}XY^{1/2})$. Thus $\Delta(I-XY)$ in an
integral can be read as $\Delta(I-X^{1/2}YX^{1/2})$. A polynomial
identity on the open cone extends to $V$ wherever its two sides are
polynomial in the entries.

**Lean shape.**

```lean
theorem eigenvalues_sandwich_swap (hx : PSD X) (hy : PSD Y) :
    eig (sand X Y) = eig (sand Y X) := by sorry
```

**Present.** Mathlib `Matrix.charpoly_mul_comm` gives the spectral interchange by taking the factors
$X^{1/2}Y^{1/2}$ and $Y^{1/2}X^{1/2}$. `Matrix.det_one_sub_mul_comm` gives the
determinant interchange. This covers the commutative scalar cases, without the
quaternionic interpretation or a general extension theorem for the matrix functions.

**Route.** Order the eigenvalues with multiplicity. Exchange $AB$ and $BA$ in the characteristic
polynomial. For quaternions descend from the complex realization and cancel doubled
multiplicities. Establish the polynomial extension principle by restriction to lines
through an interior point.

**Size.** M.

### 1.6. Generalized powers.

**Statement.** Let $\Delta_j$ be the determinant of the
leading $j$ by $j$ block. For $s\in\mathbb C^m$, $s_{m+1}=0$, put
$$
\Delta_s(X)=\prod_{j=1}^m\Delta_j(X)^{s_j-s_{j+1}}.
$$
Positive bases use the real logarithm. Every $X>0$ has a unique
decomposition $TT^*$ with $T$ lower triangular and $t_{ii}>0$.
Then $\Delta_s(X)=\prod_i t_{ii}^{2s_i}$ and
$\Delta_s(TYT^*)=\Delta_s(TT^*)\Delta_s(Y)$ for $Y>0$.
A scalar added to a vector is added to every coordinate.

**Lean shape.**

```lean
theorem power_lower_congr (s : Fin m → ℂ) (t : Lower) (hy : PD Y) :
    power s (lowerAct t Y) = power s (lowerGram t) * power s Y := by sorry
```

**Present.** TauCeti `LinearAlgebra.Matrix.Cholesky.Equiv` gives
`eq_cholesky_of_mul_transpose_self_eq` and `choleskyEquiv`. DLMF
`GammaBeta.CholeskyCoordinates` computes
`leadingMinor_lowerTriangleMatrix_mul_transpose`. In `GammaBeta.GammaIntegrals`,
`leadingMinorPowProd_lower_conj` proves multiplicativity for natural indices, in
particular partitions. General complex powers under triangular congruence remain.

**Route.** Restrict triangular multiplication to each initial block. Apply the positive determinant
congruence law there and telescope adjacent exponents with real logarithms. For existence
in the remaining fields use the positive Schur complement and recurse on size.

**Size.** M.

## 2. Integration on matrix spaces

[Synopsis](SYNOPSIS.md#2-integration-on-matrix-spaces) · [Coverage](STRUCTURE.md#2-integration-on-matrix-spaces)

**Definitions needed.**

Build `dx : Measure V` from independent coordinates. Use the existing symmetric and Hermitian
measures with the volume comparisons in the inventory. Write `dStar` for the restriction
weighted by $\Delta^{-h}$, `dk` for Haar probability and `interval X Y` for the open matrix
interval. On triangular coordinates use `lowerMeasure` and the multiplier `jacLower` of 2.2.
`orbitMean` integrates over `dk`, `diag` forms the diagonal matrix and `weylWeight x`
includes $c_m$. `radialDensity` and `logDensity` include the same constant. `Rect l` denotes
$l$ by $m$ matrices with product volume. For rectangular arguments `gram A` means $A^*A$. The
function `polarIntegrand g` is zero off the cone and on it includes both the density in 2.5
and the frame average of $g(QX^{1/2})$.

### 2.1. Measures and Jacobians.

**Statement.** Use the product $dX$ of the independent
real coordinates on and below the diagonal. Under congruence by $g\in G$
the absolute Jacobian is $\Delta(gg^*)^h$, and
$\Delta(gXg^*)=\Delta(gg^*)\Delta(X)$. Under inversion on $\Omega$
the Jacobian is $\Delta(X)^{-2h}$. Hence
$d_*X=\Delta(X)^{-h}dX$ is invariant under both operations.
Euclidean volume for the trace pairing is $2^{(n-m)/2}dX$.

**Lean shape.**

```lean
theorem integral_congr (g : G) (hf : Integrable f dx) :
    (∫ X, f (act g X) ∂dx) = (δ (act g I)) ^ (-(h : ℂ)) * ∫ X, f X ∂dx := by sorry
```

**Present.** TauCeti's `symmetricLebesgue` and `hermitianLebesgue` have the volume comparisons
`volume_symmetricMatrix_eq_smul_symmetricLebesgue` and
`volume_hermitianMatrix_eq_smul_hermitianLebesgue`. For real matrices see
`det_symmetricCongruenceLinearMap`, `map_symmetricCongruence_symmetricLebesgue`,
`abs_det_fderiv_symmetricInv` and `map_symmetricInv_symmetricLebesgue`. DLMF
`setIntegral_posDefCone_inv` in `MatrixIntegrals` gives substitution for measurable
complex integrands. General-field Jacobians and the paired invariances of $d_*X$ remain.

**Route.** Reduce congruence to compact and positive diagonal factors. A pair of indices contributes
$d$ real coordinates. For inversion use the derivative $U\mapsto-X^{-1}UX^{-1}$ and apply
the same determinant calculation. Substitute the determinant weight to obtain the two
invariances.

**Size.** L.

### 2.2. Triangular coordinates.

**Statement.** In the decomposition of 1.6,
$$
dX=2^m\prod_{i=1}^m t_{ii}^{1+d(m-i)}\,dT,
$$
where $dT$ is the product over the positive real diagonal and all
real components below it. In particular integration against
$\mathrm{etr}(-X)\Delta_s(X)d_*X$ separates into ordinary gamma
integrals and Gaussian integrals.

**Lean shape.**

```lean
theorem cholesky_change (hf : IntegrableOn f Ω dx) :
    Eval lowerMeasure (fun t => (jacLower t : ℂ) * f (lowerGram t)) (∫ X in Ω, f X ∂dx)
      := by sorry
```

**Present.** TauCeti `LinearAlgebra.Matrix.Cholesky.Jacobian` proves
`abs_det_fderiv_choleskyReconstructionCoordinates`. The measure version
`integral_posDef_symmetricLebesgue` in `SymmetricMatrix.Cholesky` uses the positive
diagonal region. DLMF `GammaBeta.CholeskyCoordinates` proves the separated real integral
in `hasIntegralOn_multivariateGammaVecIntegrand`. The exponents for $d=2,4$ remain.

**Route.** Order the variables column by column. The diagonal block for column $i$ has one derivative
$2t_{ii}$ and $d(m-i)$ copies of $t_{ii}$. Use 1.6 for the global inverse and the
change-of-variables theorem on the positive-diagonal region.

**Size.** M.

### 2.3. Spectral integration.

**Statement.** All compact group and compact homogeneous
space averages use invariant probability measure. Put
$D(x)=\prod_{i<j}(x_i-x_j)$ and $[x]=\mathrm{diag}(x_1,\ldots,x_m)$.
For integrable $f$ on $V$,
$$
\int_V f(X)dX=c_m\int_{\mathbb R^m}|D(x)|^d
   \int_K f(k[x]k^*)\,dk\,dx,\qquad
c_m=\pi^{(n-m)/2}\prod_{j=1}^m
     \frac{\Gamma(1+\theta)}{\Gamma(1+j\theta)}.
$$
For decreasing eigenvalues multiply $c_m$ by $m!$ and restrict to that
chamber. For $\Omega$ take all $x_i>0$.

**Lean shape.**

```lean
theorem integral_spectral (hf : Integrable f dx) :
    Eval volume (fun x => (weylWeight x : ℂ) * orbitMean f (diag x)) (∫ X, f X ∂dx) := by sorry
```

**Present.** TauCeti's `measurePreserving_hermitianConj_hermitianLebesgue` and orthogonal conjugation
invariance, DLMF's `orthogonalHaar` and the Selberg weights support the formula. None
gives disintegration into eigenvalues and orbital probability with $c_m$.

**Route.** Work on the simple-spectrum locus modulo the diagonal stabilizer. The commutator with a
diagonal matrix gives the differences. The discriminant zero set is null. Fix the constant
by a Gaussian integral and the Gaussian Vandermonde integral, with separate accounting for
ordering.

**Size.** L.

### 2.4. Logarithmic coordinates.

**Statement.** With $x_i=e^{u_i}$ the radial part
of $d_*X$ on the full $\mathbb R^m$ is
$c_m\prod_{i<j}|2\sinh((u_i-u_j)/2)|^d\,du$.
The simultaneous translation of all $u_i$ corresponds to dilation
of the matrix. The hyperplane $\sum u_i=0$ describes determinant one.

**Lean shape.**

```lean
theorem logRadial_weight (u : Fin m → ℝ) :
    radialDensity (fun i => Real.exp (u i)) * Real.exp (∑ i, u i) = logDensity u := by sorry
```

**Present.** Scalar exponential substitution and the Vandermonde product are available. The invariant
radial measure in logarithmic coordinates and its restriction to the determinant-one
geometry are missing.

**Route.** Factor each exponential difference about the midpoint of its two logarithms. Each
coordinate occurs in $m-1$ pairs. Cancel the exponent with the determinant weight and the
substitution Jacobian. Apply 2.3 on the full chamber union.

**Size.** S.

### 2.5. Stiefel and Grassmann spaces.

**Statement.** For $l\ge m$ the frames
$Q\in\mathbb F^{l\times m}$ with $Q^*Q=I$ form
$U_l(\mathbb F)/U_{l-m}(\mathbb F)$. Quotienting also by the right
action of $K$ gives the Grassmannian, realized by the projections
$QQ^*$. Almost every rectangular matrix $A$ has the unique polar
decomposition $A=QX^{1/2}$ with $X=A^*A>0$. For product volume,
$$
dA=\frac{\pi^{dlm/2}}{\Gamma_m(l\theta)}
     \Delta(X)^{l\theta-h}dX\,dQ,
$$
with $\Gamma_m$ as in 3.1.

**Lean shape.**

```lean
theorem polar_integral {l : ℕ} (hl : m ≤ l) (g : Rect l → ℂ) (hg : Integrable g) :
    Eval dx (polarIntegrand g) (∫ A, g A) := by sorry
```

**Present.** TauCeti `Topology.Grassmannian.FrameQuotient` gives `unitaryQuotientHomeomorph` and
`unitaryStabilizerHomeomorph` for real and complex frames.
`Geometry.Manifold.Instances.Stiefel.Homogeneous` relates the frame models. Mathlib has
`Grassmannian`. The rectangular polar integration formula with its gamma constant
remains.

**Route.** Prove the rank-deficient locus null by a maximal minor. Disintegrate full-rank matrices
into the Gram matrix and its compact fiber. Right multiplication determines the
determinant exponent. Fix the scale by the rectangular Gaussian and 3.1, which uses
triangular coordinates independently.

**Size.** L.

## 3. Gamma, beta and Riesz integrals

[Synopsis](SYNOPSIS.md#3-gamma-beta-and-riesz-integrals) · [Coverage](STRUCTURE.md#3-gamma-beta-and-riesz-integrals)

**Definitions needed.**

Use `gammaVec : (Fin m → ℂ) → ℂ` and `gamma : ℂ → ℂ` for the products of 3.1, `beta` for the
quotient of 3.2 and `gammaKernel`, `betaKernel` for the displayed integrands relative to
`dx`. `hC` in arithmetic expressions denotes the complex cast of $h$. `simplexMeasure k`
restricts product coordinate measure to the strict domain in 3.4, and `dirichletKernel`
includes the residual factor. `detDeriv` uses the trace-dual coordinates. Define `riesz a`
through its values on compactly supported smooth tests. `PositiveDist` means nonnegative on
nonnegative real tests. `coneConv` uses proper addition on cone-supported distributions.
Distinguish `rieszMeasure t` for a real positive index in the allowed set from a complex
distribution.

### 3.1. Gamma function of the cone.

**Statement.** For $\Re s_j>\theta(j-1)$,
$$
\Gamma_m(s)=\int_\Omega \mathrm{etr}(-X)\Delta_s(X)d_*X
  =\pi^{(n-m)/2}\prod_{j=1}^m\Gamma(s_j-\theta(j-1)).
$$
These inequalities are necessary for absolute convergence. The product
gives meromorphic continuation. Write $\Gamma_m(a)$ for the constant
vector $s_j=a$. Then $\Re a>r$ is the integral range and
$\Gamma_m(a+1)/\Gamma_m(a)=\prod_{j=1}^m(a-\theta(j-1))$.

**Lean shape.**

```lean
theorem gammaVec_integrable_iff (s : Fin m → ℂ) :
    IntegrableOn (gammaKernel s) Ω dx ↔ ∀ i, θ * (i.val : ℝ) < (s i).re := by sorry
```

**Present.** Mathlib `Complex.Gamma_eq_integral` and `Complex.Gamma_add_one` cover size one. TauCeti
`integral_posDef_multivariateGamma` proves the real scalar-parameter formula. DLMF
`multivariateGamma_eq_integral` and `multivariateGammaVec_eq_integral` prove the real
cone identities for complex parameters, with $(j-1)/2$ written using zero-based indices.
`multivariateGamma_ofReal` identifies the two conventions. Necessity for the vector
integral, full continuation and the other fields remain. TauCeti's `Divergence` treats
failure of positivity of the rate matrix.

**Route.** Use 2.2 and Tonelli on the norm. Diagonal powers give exactly the listed inequalities,
including logarithmic divergence at equality. For necessity restrict all other variables
to compact boxes away from zero. Evaluate the absolutely convergent product and use scalar
gamma continuation and recurrence.

**Size.** L.

### 3.2. Beta integral of the first kind.

**Statement.** For $\Re a,\Re b>r$,
$$
B_m(a,b)=\int_{0<U<I}\Delta(U)^{a-h}\Delta(I-U)^{b-h}dU
 =\frac{\Gamma_m(a)\Gamma_m(b)}{\Gamma_m(a+b)}.
$$
Replacing $I$ by $X>0$ in the domain and integrand multiplies the
answer by $\Delta(X)^{a+b-h}$.

**Lean shape.**

```lean
theorem beta_scaled (ha : Good a) (hb : Good b) (hx : PD X) :
    Eval (dx.restrict (interval 0 X)) (betaKernel a b X) (beta a b * δ X ^ (a + b - hC))
      := by sorry
```

**Present.** Mathlib `Complex.Gamma_mul_Gamma_eq_betaIntegral` and `betaIntegral_scaled` cover the
scalar beta integral and scaling. DLMF `GammaBeta.BetaIntegrals` gives
`multivariateBeta_eq_integral` for the real interval $(0,I)$ with both real parts above
$r$. General upper endpoint and other fields remain.

**Route.** For the unit interval split a product of gamma integrals by the sum and the
congruence-normalized first summand. Check absolute convergence with real parts first.
Scale by $X^{1/2}$ using 2.1. This also supplies the real arbitrary-endpoint case.

**Size.** M.

### 3.3. Beta integral of the second kind.

**Statement.** For $\Re a,\Re b>r$,
$$
\int_\Omega\Delta(T)^{a-h}\Delta(I+T)^{-a-b}dT=B_m(a,b).
$$
The substitutions $T=U(I-U)^{-1}$ and $U=T(I+T)^{-1}$ exchange
the two beta integrals. The forward Jacobian is $\Delta(I-U)^{-2h}$.

**Lean shape.**

```lean
theorem betaPrime_integral (ha : Good a) (hb : Good b) :
    Eval (dx.restrict Ω) (fun T => δ T ^ (a - hC) * δ (I + T) ^ (-(a + b))) (beta a b)
      := by sorry
```

**Present.** TauCeti `Analysis.SpecialFunctions.Beta.Basic` proves `integral_rpow_mul_one_add_rpow`
for positive real parameters in size one. DLMF `multivariateBeta_eq_integral_posDefCone`
proves the real matrix evaluation for complex parameters. The full substitution with its
Jacobian across fields remains.

**Route.** Write the forward map as $(I-U)^{-1}-I$. Use order reversal of inversion for its domain
and 2.1 for the derivative. Substitute in 3.2, keeping all bases positive.

**Size.** M.

### 3.4. Dirichlet integral.

**Statement.** Let $U_1,\ldots,U_k>0$ have sum less
than $I$, and set $U_{k+1}=I-\sum_{i=1}^kU_i$. For $\Re a_i>r$,
$$
\int\prod_{i=1}^{k+1}\Delta(U_i)^{a_i-h}\,dU_1\cdots dU_k
=\frac{\prod_i\Gamma_m(a_i)}{\Gamma_m(\sum_i a_i)}.
$$

**Lean shape.**

```lean
theorem dirichlet_integral {k : ℕ} (a : Fin (k + 1) → ℂ) (ha : ∀ i, Good (a i)) :
    Eval (simplexMeasure k) (dirichletKernel a) ((∏ i, gamma (a i)) / gamma (∑ i, a i))
      := by sorry
```

**Present.** TauCeti `Dirichlet.Density` gives `lintegral_dirichletChartPDF_eq_one` for real scalar
shapes. DLMF `Gamma.Multidimensional.LaguerreSelbergLimit` gives
`dirichlet_simplex_full` with complex exponents of positive real part for size one. For
two factors the real matrix case is `multivariateBeta_eq_integral` in 3.2. No arbitrary
matrix simplex evaluation was found.

**Route.** Integrate the last free variable using 3.2 at the residual endpoint. Merge the final two
parameters. Run the induction for the norm first. The empty family has residual $I$ and
unit mass.

**Size.** M.

### 3.5. Determinant differential operator.

**Statement.** Let $\Delta(\partial)$
be the constant-coefficient operator with symbol $\Delta$ for the trace
pairing, so its value on $\exp\langle X,Y\rangle$ is
$\Delta(Y)\exp\langle X,Y\rangle$. On $\Omega$,
$$
\Delta(\partial)\Delta(X)^s
 =\prod_{j=0}^{m-1}(s+j\theta)\,\Delta(X)^{s-1}.
$$
In real symmetric coordinates the off-diagonal entries of the gradient
are half the corresponding coordinate derivatives.

**Lean shape.**

```lean
theorem detDeriv_det_cpow (s : ℂ) (hx : PD X) :
    detDeriv (fun Y => δ Y ^ s) X = (∏ i : Fin m, s + (θ : ℂ) * i.val) * δ X ^ (s - 1)
      := by sorry
```

**Present.** Mathlib `Complex.hasStrictDerivAt_cpow_const` gives the size-one power derivative on the
positive ray. Matrix determinant differentiation and the trace pairing are ingredients.
The order-$m$ Cayley identity is missing.

**Route.** Define the symbol with the trace-dual basis. Differentiate the scalar determinant Laplace
formula from 4.3 under the integral for a left half-plane of $s$. Evaluate the shifted
gamma factor. Both sides at fixed positive $X$ are entire in $s$.

**Size.** L.

### 3.6. Riesz distributions.

**Statement.** For $\Re a>r$ put
$R_a(dX)=\mathbf1_\Omega(X)\Delta(X)^{a-h}dX/\Gamma_m(a)$.
This family extends to an entire distribution-valued function of $a$
supported in $\overline\Omega$. It satisfies
$$
R_0=\delta_0,\qquad R_a*R_b=R_{a+b},\qquad
\Delta(\partial)R_a=R_{a-1}.
$$
Convolution here uses addition in $V$.

**Lean shape.**

```lean
theorem riesz_convolution (a b : ℂ) :
    coneConv (riesz a) (riesz b) = riesz (a + b) := by sorry
```

**Present.** DLMF's gamma integral and the Laplace transform of determinant powers treat the
integrable range. Neither this calculation nor Mathlib's distribution theory gives the
entire Riesz family, its convolution law or its differential shift.

**Route.** Use 3.5 for the differential shift where boundary derivatives vanish. Define continuation
against each compactly supported smooth test function by integer shifts. Check
independence on overlaps. Addition is proper on the closed cone product, so convolution is
defined there. Use 3.2 and continue in both variables. Identify $R_0$ by Laplace
uniqueness.

**Size.** L.

### 3.7. Positivity and rank.

**Statement.** For real $a$, $R_a$ is a positive
measure exactly for
$a\in\{0,\theta,\ldots,(m-1)\theta\}\cup(r,\infty)$.
For $a=j\theta$, $0\le j<m$, it is concentrated on matrices of rank
$j$, with closed support the nonnegative matrices of rank at most $j$.
The measure $\mathrm{etr}(-X)R_a(dX)$ has total mass one throughout
this set.

**Lean shape.**

```lean
theorem riesz_positive_iff (t : ℝ) :
    PositiveDist (riesz t) ↔ (∃ j : Fin m, t = θ * j.val) ∨ r < t := by sorry
```

**Present.** TauCeti `Probability.Distributions.Wishart.Rank` and `GramSupport` give
`ae_rank_eq_wishartGramMeasure` and `support_wishartGramMeasure_of_posDef` for the real
Gaussian Gram model. They give the rank and support of the corresponding tilted laws.
TauCeti and DLMF give the normalizing integral in the continuous real-cone range in 3.1.
Identification with continued Riesz distributions and the necessity of the positivity
set are missing.

**Route.** Construct discrete positive measures by Gram pushforward of rectangular Lebesgue measure,
including the zero-row case. Compare Laplace transforms. For necessity test successive
principal minors against the exponentially tilted measure. Their falling products exclude
the intervals between allowed values. Use density of full-rank frames for support.

**Size.** L.

## 4. Laplace transforms and fractional integration

[Synopsis](SYNOPSIS.md#4-laplace-transforms-and-fractional-integration) · [Coverage](STRUCTURE.md#4-laplace-transforms-and-fractional-integration)

**Definitions needed.**

Represent a tube point `Z` by its two real parts, `realPart Z` and the imaginary component.
`Damp f S` is integrability of $e^{-\langle S,X\rangle}f(X)$ on the cone. `slice f S T` is
`laplace f` at $S+iT$. `inversionKernel` includes the coefficient in 4.2. `powerKernel`
includes $\Delta^{-h}$ relative to coordinate measure. `conv` denotes addition after
extension by zero. `TestOnCone` requires smoothness and compact support contained in the open
cone. `fractional` is the integral of 4.5. `above X` consists of $Y>X$ and `koberRightKernel`
includes the entire prefactor of 4.6.

### 4.1. Tube domain.

**Statement.** For $Z=S+iT$, $S,T\in V$, $S>0$, set
$$
\mathcal Lf(Z)=\int_\Omega e^{-\langle Z,X\rangle}f(X)dX.
$$
If absolutely convergent at every $S>0$, the transform is holomorphic
on this tube and determines $f$ up to null sets. The polynomial
$\Delta(Z)$ has no zero there. Its logarithm is the holomorphic
continuation of the real logarithm from $\Omega$.

**Lean shape.**

```lean
theorem analyticAt_laplace (hf : ∀ S : V, PD S → Damp f S) (hz : PD (realPart Z)) :
    AnalyticAt ℂ (laplace f) Z := by sorry
```

**Present.** DLMF `GammaBeta.LaplaceTransform` proves
`matrixLaplaceTransform_integrableOn_analyticOnNhd` on $\Re Z>X_0>0$ for measurable data
with a strict exponential envelope $\|f(X)\|<\mathrm{etr}(-X_0X)$. Analyticity under the
synopsis's absolute convergence assumption, uniqueness and the holomorphic determinant
logarithm on the full tube remain.

**Route.** Keep a smaller positive real part to dominate every derivative by one integrable envelope.
Use Fourier uniqueness on a vertical slice. For the logarithm, prove nonvanishing by
reducing to $I+iT$ and use convexity of the tube.

**Size.** L.

### 4.2. Inversion.

**Statement.** Extend $f$ by zero off $\Omega$. If
$e^{-\langle S,\cdot\rangle}f$ and $T\mapsto\mathcal Lf(S+iT)$
are integrable for a fixed $S>0$, then at continuity points in $\Omega$
$$
f(X)=\frac{2^{n-m}}{(2\pi)^n}\int_V
   e^{\langle S+iT,X\rangle}\mathcal Lf(S+iT)\,dT.
$$
The power of two accounts for the off-diagonal coordinates of 2.1.

**Lean shape.**

```lean
theorem laplace_inversion (hs : PD S) (hf : Damp f S) (hg : Integrable (slice f S) dx)
    (hx : PD X) (hcX : ContinuousAt f X) :
    Eval dx (inversionKernel f S X) (f X) := by sorry
```

**Present.** `matrixLaplaceTransform_inversion` uses the same envelope, continuity on the positive
cone and integrability on the vertical slice. The real symmetric coefficient includes
$2^{m(m-1)/2}$. Mathlib `MeasureTheory.Integrable.fourierInv_fourier_eq` supplies the
general inversion theorem. The weaker pointwise assumptions and other fields are
outstanding.

**Route.** Extend the damped function by zero. A neighborhood of $X$ lies in the cone, so continuity
at that point suffices. Apply Fourier inversion in independent coordinates. The trace
pairing doubles exactly $n-m$ frequencies. Include the prefactor in the kernel.

**Size.** M.

### 4.3. Powers under the transform.

**Statement.** For $S>0$ and $\Re s_j>\theta(j-1)$ for every $j$,
$$
\int_\Omega\mathrm{etr}(-SX)\Delta_s(X)d_*X
   =\Gamma_m(s)\Delta_s(S^{-1}).
$$
For a scalar exponent this gives $\mathcal LR_a(Z)=\Delta(Z)^{-a}$
on the tube, also by distributional continuation. For a vector exponent
the leading minors of $S^{-1}$ involve the trailing minors of $S$.

**Lean shape.**

```lean
theorem laplace_power (hs : PD S) (s : Fin m → ℂ) (ha : ∀ i, θ * (i.val : ℝ) < (s i).re) :
    Eval (dx.restrict Ω) (powerKernel S s) (gammaVec s * power s (inv S)) := by sorry
```

**Present.** TauCeti `integral_det_rpow_mul_exp_neg_trace_inv_mul` handles real powers with positive
rate in conjunction with `integrableOn_posDef_det_rpow_mul_exp_neg_trace_mul`. In size
one `integral_cpow_mul_exp_neg_mul_Ioi_of_re_pos` allows complex rate. DLMF
`hasIntegralOn_laplace_det_cpow` allows complex powers.
`hasIntegralOn_laplace_leadingMinorPowProd` handles $s=a+\kappa$ for partitions and
$\Re a>r$, with the power at $S^{-1}$. Arbitrary vector weights, the complex tube and
continuation remain.

**Route.** Factor $S^{-1}$ itself by lower Cholesky so that the leading blocks stay triangular. Apply
1.6 and invariance of $d_*X$. For scalar powers continue in the tube, then in the
parameter by 3.6.

**Size.** M.

### 4.4. Cone convolution.

**Statement.** For functions supported on the cone put
$(f*g)(X)=\int_{0<Y<X} f(X-Y)g(Y)dY$. If both transforms converge
absolutely at $S$, the convolution exists almost everywhere and
$\mathcal L(f*g)(S+iT)=\mathcal Lf(S+iT)\mathcal Lg(S+iT)$.

**Lean shape.**

```lean
theorem laplace_convolution (hs : PD S) (hf : Damp f S) (hg : Damp g S) :
    Damp (conv f g) S ∧ slice (conv f g) S T = slice f S T * slice g S T := by sorry
```

**Present.** DLMF `matrixLaplaceTransform_matrixConvolution` proves multiplicativity for measurable
functions with the common envelope of 4.1. Mathlib `Analysis.Fourier.Convolution` treats
ordinary convolution. The general absolutely damped cone version and the
almost-everywhere existence assertion remain.

**Route.** Convolve the two zero-extended damped functions in the additive space. Apply Tonelli to
their norms and identify the inner integral almost everywhere. Use the character law of
the oscillatory factor for multiplicativity.

**Size.** M.

### 4.5. Riemann–Liouville integral.

**Statement.** For $\Re a>r$ and smooth $f$
compactly supported in $\Omega$, define
$$
I^af(X)=\frac1{\Gamma_m(a)}\int_{0<Y<X}\Delta(X-Y)^{a-h}f(Y)dY.
$$
Its Laplace multiplier is $\Delta(Z)^{-a}$. The integrals satisfy
$I^a I^b=I^{a+b}$ for $\Re a,\Re b>r$. Distributionally,
$I^af=R_a*f$ extends these identities and $I^0f=f$.

**Lean shape.**

```lean
theorem fractional_add (ha : Good a) (hb : Good b) (hf : TestOnCone f) (hx : PD X) :
    fractional a (fractional b f) X = fractional (a + b) f X := by sorry
```

**Present.** `matrixConvolution` and the determinant transform are ingredients for fractional
integration. No theorem identifies the stated integral with a continued convolution
operator and proves its laws.

**Route.** Reverse the triangular integration order. Bound the absolute integral with the
compact-support supremum and 3.2 for real parts. Evaluate the inner interval beta
integral. Use 4.4 for the multiplier and 3.6 for extension.

**Size.** M.

### 4.6. Kober integrals.

**Statement.** For $\Re a>r$ define, where absolutely
convergent,
$$
\begin{aligned}
K^+_{u,a}f(X)&=\frac{\Delta(X)^{-u-a}}{\Gamma_m(a)}
   \int_{0<Y<X}\Delta(Y)^u\Delta(X-Y)^{a-h}f(Y)dY,\\
K^-_{u,a}f(X)&=\frac{\Delta(X)^u}{\Gamma_m(a)}
   \int_{Y>X}\Delta(Y)^{-u-a}\Delta(Y-X)^{a-h}f(Y)dY.
\end{aligned}
$$
On $f(Y)=\Delta(Y)^s$ the outputs are multiples of $\Delta(X)^s$.
The multipliers are $\Gamma_m(v)/\Gamma_m(v+a)$ with
$v=u+s+h$ for $K^+$ and $v=u-s$ for $K^-$, provided $\Re v>r$.

**Lean shape.**

```lean
theorem kober_right_power (ha : Good a) (hv : Good (u - s)) (hx : PD X) :
    Eval (dx.restrict (above X)) (koberRightKernel u a (fun Y => δ Y ^ s) X) (gamma (u - s) /
      gamma (u - s + a) * δ X ^ s) := by sorry
```

**Present.** Scalar beta evaluation and DLMF's two matrix beta integrals provide the constants. The
Kober operators and both actions on determinant powers are missing.

**Route.** Translate the right integral by $X$ and scale by $X^{1/2}$ to obtain 3.3 with parameters
$a,u-s$. For the left integral use 3.2 directly with $u+s+h,a$. Keep the outer factors in
the kernels.

**Size.** S.

## 5. Spherical functions and zonal polynomials

[Synopsis](SYNOPSIS.md#5-spherical-functions-and-zonal-polynomials) · [Coverage](STRUCTURE.md#5-spherical-functions-and-zonal-polynomials)

**Definitions needed.**

For `Shape m k` use diagrams of size $k$ with at most $m$ rows or the equivalent antitone
vectors of 5.3. `row` is the padded length, `Addable` tests a legal corner, and `addBox`
increases the weight by one. `spherical s` is the compact average, `phi κ` its polynomial
specialization and `sphericalPoly κ` the invariant polynomial before evaluation.
`IsBasisFamily` means linear independence and span equal to the full invariant homogeneous
subspace. `RadialCompact` means continuous, compactly supported in the cone and conjugation
invariant. `sphTransform` and `starConv` use `dStar`. `zonal` is the real polynomial in the
trace convention. `jack` and `jackC` are the monic and trace-scaled polynomials in eigenvalue
variables. `jackOp` uses polynomial divided differences, `eigenvalue` the sum in 5.6.
`shifted θ a κ` is complex valued, `shiftedReal` its real product. `hook` and `hookPrime` use
arms and legs, and `evalOnes` evaluates a polynomial at all ones.

### 5.1. Spherical mean.

**Statement.** For $s\in\mathbb C^m$ put
$\phi_s(X)=\int_K\Delta_s(kXk^*)dk$ on $\Omega$. Then
$\phi_s(I)=1$, $\phi_{s+a}(X)=\Delta(X)^a\phi_s(X)$ and
$$
\int_K\phi_s(X^{1/2}kYk^*X^{1/2})dk=\phi_s(X)\phi_s(Y).
$$
These functions are joint eigenfunctions of the $G$-invariant
differential operators on $\Omega$. The spectral parameter with
permutation symmetry is $s-\rho$, where
$\rho_j=\theta(j-(m+1)/2)$.

**Lean shape.**

```lean
theorem spherical_product (s : Fin m → ℂ) (hx : PD X) (hy : PD Y) :
    Eval dk (fun k => spherical s (sand X (rotate k Y))) (spherical s X * spherical s Y)
      := by sorry
```

**Present.** DLMF `zonalPolynomial_conj` gives invariance for a scaled partition average. There is no
general $\phi_s$ with its product formula, shifted symmetry or invariant differential
equations.

**Route.** Insert a second compact average and factor the conjugated square root as triangular times
unitary. Absorb the unitary factor by Haar invariance and apply 1.6. For shifted
permutation symmetry reduce adjacent swaps to a rank-two beta integral. Differentiate the
product identity at the identity for invariant operators.

**Size.** L.

### 5.2. Spherical transform.

**Statement.** For continuous compactly supported
$K$-invariant $f$ on $\Omega$ set
$\widehat f(s)=\int_\Omega f(X)\phi_s(X)d_*X$.
The multiplicative convolution
$$
(f\star g)(X)=\int_\Omega f(Y)g(Y^{-1/2}XY^{-1/2})d_*Y
$$
of two such functions is commutative and
$\widehat{f\star g}(s)=\widehat f(s)\widehat g(s)$.
On the scalar line $s=(a,\ldots,a)$ this transform integrates
against $\Delta(X)^a$. By 4.3 the transform of
$\mathrm{etr}(-X)\Delta(X)^b$ is $\Gamma_m(s+b)$ in the range of 3.1.

**Lean shape.**

```lean
theorem sphericalTransform_star (hf : RadialCompact f) (hg : RadialCompact g)
    (s : Fin m → ℂ) :
    sphTransform (starConv f g) s = sphTransform f s * sphTransform g s := by sorry
```

**Present.** On the scalar line the kernel is a determinant power and DLMF
`multivariateGamma_eq_integral` gives the real gamma transform value. The vector
integral in 3.1 lacks the spherical average. No general spherical transform or
multiplicative convolution theorem was found.

**Route.** Use congruence invariance to pull the inner integral to the cone, insert a compact average
and apply 5.1. For commutativity lift to bi-invariant functions on $G$ and use the
anti-automorphism $g\mapsto g^*$ fixing double cosets. Average 4.3 at identity for the
gamma value.

**Size.** M.

### 5.3. Partitions (covered prerequisite)

A partition $\kappa$ of $k$ with at most $m$
parts is $\kappa_1\ge\cdots\ge\kappa_m\ge0$ integral with
$|\kappa|=\sum_i\kappa_i=k$. Zero parts may be suppressed.
Write $\mu\subseteq\kappa$ for componentwise inequality. For equal
weights write $\mu\preceq\kappa$ if each initial sum for $\mu$ is
at most the corresponding sum for $\kappa$.

Mathlib `Nat.Partition` and `YoungDiagram` supply parts and diagrams. TauCeti
`Combinatorics.Enumerative.Partition.Dominance` gives `Nat.Partition.Dominates` and
`dominates_iff_forall_fin`. `Combinatorics.Young.Diagram` gives `le_iff_forall_rowLen_le` and
`card_eq_sum_range_rowLen`. A diagram of size $k$ with at most $m$ rows has exactly the
required padded row lengths. DLMF `partitions` and `mem_partitions` use antitone vectors of
sum $k$ directly.

### 5.4. Spherical polynomials.

**Statement.** For a partition the exponents in 1.6
are nonnegative integers. The average $\Phi_\kappa=\phi_\kappa$
extends to a homogeneous polynomial of degree $k$ on $V$.
The $\Phi_\kappa$ of weight $k$ form a basis for the invariant
homogeneous polynomials of degree $k$. The space generated by the
translates $X\mapsto\Delta_\kappa(gXg^*)$ has a one-dimensional
$K$-fixed subspace spanned by $\Phi_\kappa$.

**Lean shape.**

```lean
theorem spherical_basis (k : ℕ) :
    IsBasisFamily (fun κ : Shape m k => sphericalPoly κ) := by sorry
```

**Present.** DLMF `Zonal` proves `zonalPolynomial_exists_symmetric`,
`zonalPolynomial_eq_diagonal_eigenvalues` and `zonalPolynomial_smul` for the scaled real
polynomial. The polynomial is in eigenvalues. The full invariant basis in matrix entries
and the fixed-line assertion remain.

**Route.** Restrict to the diagonal. Expand principal minors of a conjugate by squared minor
coefficients, using the corresponding quaternionic minor identity there. Prove dominance
triangularity with strictly positive diagonal coefficient. Lift by spectral restriction
and symmetric generators. For the fixed line, identify the irreducible span of each
highest-weight vector and the rank of the averaging projection.

**Size.** L.

### 5.5. Zonal normalization.

**Statement.** Choose the multiples $C_\kappa$ of
$\Phi_\kappa$ by
$$
\sum_{|\kappa|=k} C_\kappa(X)=(\mathrm{tr}\,X)^k,\qquad
\Phi_\kappa(X)=C_\kappa(X)/C_\kappa(I).
$$
In particular $C_0=1$, $C_{(1)}=\mathrm{tr}$ and
$C_\kappa(I)>0$. For $X\ge0$, $C_\kappa(X)\ge0$, with vanishing
exactly when the number of positive parts exceeds $\mathrm{rank}\,X$.

**Lean shape.**

```lean
theorem sum_zonal (k : ℕ) (X : V) :
    ∑ κ : Shape m k, zonal κ X = tr X ^ k := by sorry
```

**Present.** `zonalPolynomial_nonneg` is proved for positive definite real arguments.
`zonalPolynomial_zero` evaluates at the zero matrix, and `zonalPolynomial_fin_one` gives
the monomial in size one. The trace normalization `sum_zonalPolynomial` is admitted.
Positivity of every normalization, the singular rank criterion and the full trace
decomposition remain.

**Route.** Define the individual normalization independently by 5.8. Expand the trace power by the
one-box Jack rule and identify its coefficients by induction. Prove the compact average is
positive exactly when a principal block of the required size can be positive. Do not use
the DLMF trace sum or a bound depending on it.

**Size.** L.

### 5.6. Jack parameter and eigenoperator.

**Statement.** Set $\alpha=1/\theta$.
As a symmetric polynomial in $x$, $C_\kappa$ is a multiple of the
monic Jack polynomial $P_\kappa^{(\alpha)}$. The latter has leading
monomial symmetric function $m_\kappa$ (sum over distinct permutations)
and lower terms $m_\mu$ with $\mu\prec\kappa$. It is an eigenfunction of
$$
\mathcal D=\sum_i x_i^2\partial_i^2+
   2\theta\sum_{i\ne j}\frac{x_i^2}{x_i-x_j}\partial_i
$$
with eigenvalue $\sum_i\kappa_i(\kappa_i-1+2\theta(m-i))$.
Triangularity and this equation specify $P_\kappa^{(\alpha)}$ for
every $\alpha>0$. The classical parameters are $2,1,1/2$ respectively.

**Lean shape.**

```lean
theorem jack_eigen (ha : 0 < α) (κ : Shape m k) :
    jackOp α (jack α κ) = eigenvalue α κ • jack α κ := by sorry
```

**Present.** TauCeti `RingTheory.MvPolynomial.Symmetric.Schur.Monomial` gives
`schurPoly_eq_sum_kostkaNumber_smul_msymm` for the Schur specialization, with
`kostkaNumber_self` and `dominates_of_kostkaNumber_ne_zero` in
`Combinatorics.Young.Kostka` giving triangularity. The identification with Jack
polynomials, arbitrary parameter and eigenoperator remain.

**Route.** Pair the divided differences before dividing and prove polynomial divisibility by
$x_i-x_j$. Compute the action on monomial symmetric functions. Only comparable shapes need
separated eigenvalues. Solve the resulting triangular system and compare the radial
invariant operator at the three field parameters.

**Size.** L.

### 5.7. Generalized factorials.

**Statement.** Write $(a)_j=\prod_{t=0}^{j-1}(a+t)$,
with the empty product one. Then
$$
(a)_\kappa=\prod_{i=1}^m(a-(i-1)\theta)_{\kappa_i}
  =\frac{\Gamma_m(a+\kappa)}{\Gamma_m(a)}
$$
wherever the gamma factors are finite. The polynomial product defines
the value at exceptional parameters. Adding one box in row $i$
multiplies it by $a+\kappa_i-(i-1)\theta$.

**Lean shape.**

```lean
theorem factorial_addBox (a : ℂ) (κ : Shape m k) (i : Fin m) (hi : Addable κ i) :
    shifted θ a (addBox κ i hi) = shifted θ a κ * (a + (row κ i : ℂ) - (θ : ℂ) * i.val)
      := by sorry
```

**Present.** Mathlib `ascPochhammer_succ_eval` handles the scalar step. DLMF
`partitionalShiftedFactorial` uses the real-cone shifts and
`multivariateGammaVec_add_div` proves the gamma quotient when the denominator gamma is
nonzero. The uniform shift and box rule for all parameters remain.

**Route.** Separate row $i$ in the finite product and use the scalar successor formula before any
cancellation. For the quotient use the gamma recurrence at each regular shift. Prove the
product version independently at exceptional parameters.

**Size.** S.

### 5.8. Hook products.

**Statement.** For a box $(i,j)$ of $\kappa$ let
$A=\kappa_i-j$ and $L=\#\{t>i:\kappa_t\ge j\}$. Define
$H_\kappa=\prod(\alpha A+L+1)$ and
$H'_\kappa=\prod(\alpha(A+1)+L)$ over all boxes. Then
$$
C_\kappa=\frac{\alpha^k k!}{H'_\kappa}P_\kappa^{(\alpha)},\qquad
C_\kappa(I)=\frac{\alpha^{2k} k!(m/\alpha)_\kappa}
                      {H_\kappa H'_\kappa}.
$$
These formulas and 5.5 give the trace normalization also for arbitrary
positive Jack parameter.

**Lean shape.**

```lean
theorem zonalAtOne_eq_hooks (ha : 0 < α) (κ : Shape m k) :
    evalOnes (jackC α κ) = α ^ (2 * k) * k.factorial * shiftedReal (1 / α) (m / α) κ / (hook α κ
      * hookPrime α κ) := by sorry
```

**Present.** TauCeti `Combinatorics.Young.HookLength.Basic` supplies `armLength`, `legLength` and
`hookLength`, with `standardCount_eq_factorial_div_prod_hookLength` for ordinary hooks.
DLMF `zonalPolynomialAtOne_single` evaluates the identity constant for real one-row
shapes. General Jack hook products and their normalization identities remain.

**Route.** Count arms and legs in diagram coordinates. Establish monic Jack evaluation at ones by the
branching rule and induction on the number of variables. Convert the leading coefficient
to the trace convention using the hook recursion. Keep the two hook factors separate at
$\alpha\ne1$.

**Size.** L.

## 6. Polynomial identities and integral formulas

[Synopsis](SYNOPSIS.md#6-polynomial-identities-and-integral-formulas) · [Coverage](STRUCTURE.md#6-polynomial-identities-and-integral-formulas)

**Definitions needed.**

Use `zonalRowTwo` for the one-row quadratic, `trSquare X` for $\mathrm{tr}(X^2)$ and
`binomShape` for the translation coefficients, zero outside inclusion. `radius` is maximum
absolute eigenvalue. `binomialTerm` sums a single degree including the factorial.
`zonalKernel` is the integral kernel in 6.5. `betaAvgKernel a b g` multiplies $g$ by the
complex beta density on $(0,I)$, including its normalizing constant, and vanishes elsewhere.
Use an ordinary positive measure only for real positive shapes in the integral range.

### 6.1. Degree two.

**Statement.** For $p_j=\mathrm{tr}(X^j)$,
$$
C_{(2)}(X)=\frac{p_1^2+\alpha p_2}{1+\alpha},\qquad
C_{(1,1)}(X)=\frac{\alpha(p_1^2-p_2)}{1+\alpha}.
$$
The second term is zero in size one. In the real case the coefficients
of $p_2$ are $2/3$ and $-2/3$.

**Lean shape.**

```lean
theorem zonal_two (X : V) :
    (1 + α) * zonalRowTwo X = tr X ^ 2 + α * trSquare X := by sorry
```

**Present.** DLMF `zonalPolynomial_fin_one` gives $C_{(2)}(x)=x^2$. No two-shape degree-two
decomposition for $m\ge2$ was located.

**Route.** Compute the average of a squared rank-one quadratic form from the first two moments of a
random unit vector. Alternatively diagonalize the degree-two Jack operator. Subtract the
row term from the trace square. The missing column in size one contributes zero.

**Size.** S.

### 6.2. Averaging a product.

**Statement.** For $X,Y\ge0$,
$$
\int_K C_\kappa(XkYk^*)dk
     =\frac{C_\kappa(X)C_\kappa(Y)}{C_\kappa(I)}.
$$
In degree one this gives
$\int_K\mathrm{tr}(XkYk^*)dk=\mathrm{tr}(X)\mathrm{tr}(Y)/m$.

**Lean shape.**

```lean
theorem integral_zonal_rotate (κ : Shape m k) (hx : PSD X) (hy : PSD Y) :
    Eval dk (fun u => zonal κ (sand X (rotate u Y))) (zonal κ X * zonal κ Y / zonal κ I)
      := by sorry
```

**Present.** DLMF's orthogonal invariance and Haar integral definition concern a single argument.
They do not prove factorization of the mean of a product, even at the level of a general
trace integral.

**Route.** Apply 5.1 for integral parameters, then scale using 5.5. Pass to the boundary through
$X+\varepsilon I,Y+\varepsilon I$. Compactness bounds the integrand uniformly for
$0\le\varepsilon\le1$.

**Size.** M.

### 6.3. Generalized binomial coefficients.

**Statement.** Define
$\binom{\kappa}{\mu}$ by translation,
$$
\Phi_\kappa(I+X)=\sum_{\mu\subseteq\kappa}
     \binom{\kappa}{\mu}\Phi_\mu(X).
$$
The coefficients at $0$ and $\kappa$ equal one, and their sum over
$|\mu|=j$ is $\binom{k}{j}$. Translation by $tI$ inserts a factor
$t^{k-|\mu|}$ in each term.

**Lean shape.**

```lean
theorem sum_binomial_weight (κ : Shape m k) (j : ℕ) :
    ∑ μ : Shape m j, binomShape κ μ = (k.choose j : ℝ) := by sorry
```

**Present.** Mathlib `add_pow` is the scalar translation formula. DLMF's `zonalPolynomial_fin_one`
identifies the scalar monomial. The coefficients of the multivariate translation,
containment and weight sums are missing.

**Route.** Expand translation by the identity in the homogeneous basis. Show that the derivative
along $I$ removes a single corner via the Jack lowering formula. Iteration gives
containment. Substitute $tI$ and compare coefficients to obtain the weight sum.

**Size.** L.

### 6.4. Exponential and binomial expansions.

**Statement.** For $X\in V$,
$$
\mathrm{etr}(X)=\sum_\kappa\frac{C_\kappa(X)}{|\kappa|!}.
$$
For $\|X\|=\max_i|x_i|<1$ and $a\in\mathbb C$,
$$
\Delta(I-X)^{-a}=\sum_\kappa(a)_\kappa
       \frac{C_\kappa(X)}{|\kappa|!}.
$$
Both sums are grouped by total degree. When $a=-N$ is a nonpositive
integer the second identity is polynomial and holds for all $X$.

**Lean shape.**

```lean
theorem hasSum_binomial (a : ℂ) (hx : radius X < 1) :
    HasSum (binomialTerm a X) (δ (I - X) ^ (-a)) := by sorry
```

**Present.** Mathlib `Complex.regularizedHGFun_zero_zero` and DLMF
`Hypergeometric.regularizedHGFun_singleton_zero` give the scalar exponential and
binomial functions. The matrix exponential theorem `matrixHypergeometric0F0_eq_expTrace`
uses the admitted trace sum. `matrixHypergeometric1F0_eq_det_cpow` is itself admitted,
even with $0<T<I$.

**Route.** For $\Re a>r$ integrate the exponential expansion against the gamma weight using 6.5 after
a compact average. Dominate by a positive scalar exponential with rate less than one.
Extend the coefficient identity polynomially in $a$, then sum using independent absolute
estimates. The exponential series uses 5.5 directly.

**Size.** L.

### 6.5. Laplace integral of a zonal polynomial.

**Statement.** For $S>0$, $Y\ge0$,
$\Re a>r$,
$$
\int_\Omega\mathrm{etr}(-SX)\Delta(X)^{a-h}C_\kappa(XY)dX
=\Gamma_m(a)(a)_\kappa\Delta(S)^{-a}C_\kappa(S^{-1}Y).
$$

**Lean shape.**

```lean
theorem laplace_zonal (κ : Shape m k) (ha : Good a) (hs : PD S) (hy : PSD Y) :
    Eval (dx.restrict Ω) (zonalKernel κ a S Y) (gamma a * shifted θ a κ * δ S ^ (-a) * zonal κ
      (sand (inv S) Y)) := by sorry
```

**Present.** `hasIntegralOn_zonalPolynomial_laplace` in `Zonal` proves the real case $Y=I$ with
$\Re a>r$, with gamma factor written as $\Gamma_m(a+\kappa)$. The free factor $Y$ and
other fields remain.

**Route.** Scale to unit rate, interchange paired products by 1.5, then insert 6.2. At identity
integrate the principal-minor average by 3.1 with the shifted vector. This route needs no
hypergeometric series.

**Size.** M.

### 6.6. Beta integral of a zonal polynomial.

**Statement.** Write
$d\beta_{a,b}(U)=\Delta(U)^{a-h}\Delta(I-U)^{b-h}dU/B_m(a,b)$ on
$0<U<I$ for $\Re a,\Re b>r$. For $Y\in V$,
$$
\int C_\kappa(UY)d\beta_{a,b}(U)
     =\frac{(a)_\kappa}{(a+b)_\kappa} C_\kappa(Y).
$$
In particular integration against this kernel acts diagonally on
the invariant polynomials.

**Lean shape.**

```lean
theorem beta_zonal (κ : Shape m k) (ha : Good a) (hb : Good b) (Y : V) :
    Eval dx (betaAvgKernel a b (fun U => zonal κ (sand U Y))) (shifted θ a κ / shifted θ (a + b)
      κ * zonal κ Y) := by sorry
```

**Present.** TauCeti `integral_pow_betaMeasure_eq_prod` gives the scalar beta moment. DLMF
`hasIntegralOn_zonalPolynomial_beta` handles the positive definite real $Y$ case with
the sandwich $U^{1/2}YU^{1/2}$ and unnormalized density. Extension to arbitrary
Hermitian $Y$ and other fields remains.

**Route.** Evaluate the unit argument using the sum substitution of 3.2 and 6.5. Apply compact
averaging for positive $Y$. Both sides are polynomial in its entries, with integrable
coefficient functions on the bounded interval, so extend to all $Y$.

**Size.** M.

## 7. Hypergeometric series

[Synopsis](SYNOPSIS.md#7-hypergeometric-series) · [Coverage](STRUCTURE.md#7-hypergeometric-series)

**Definitions needed.**

`Regular θ B` excludes all shifted lower poles for the fixed size. `weight θ A B κ` is the
quotient of shifted products. `term` and `termEig` sum a single weight on matrices and
eigenvalue vectors, respectively. `pfq` and `pfqTwo` sum those degrees and the corresponding
two-spectrum expansion. `partialPFQ A B N` retains weights through $N$. `Region A B u` means
$p\le q$ or $p=q+1$ and $u<1$. Use finite sums for terminating series outside this predicate.
`padZero` appends zeros to the indicated length.

### 7.1. Parameters.

**Statement.** For lists $A=(a_1,\ldots,a_p)$,
$B=(b_1,\ldots,b_q)$ write
$w_\kappa(A;B)=\prod_i(a_i)_\kappa/\prod_j(b_j)_\kappa$.
Throughout the series formulas require admissible lower parameters,
meaning $b_j-(i-1)\theta\notin\{0,-1,-2,\ldots\}$ for every $j$ and
$1\le i\le m$. Empty lists are allowed. A common admissible parameter
can be cancelled. Values at poles require a separate limiting or
regularization prescription.

**Lean shape.**

```lean
theorem weight_cancel (hb : Regular θ B) (hc : Regular θ [c]) (κ : Shape m k) :
    weight θ (c :: A) (c :: B) κ = weight θ A B κ := by sorry
```

**Present.** In `Generalized`, `partitionalShiftedFactorial_ne_zero` converts nonvanishing of the
real-cone gamma product to nonvanishing for every partition.
`matrixHypergeometric2F1_self_right` cancels a common parameter for this pair of lists.
General list cancellation and general shifts remain.

**Route.** Prove rowwise nonvanishing from the excluded shifts. Conversely a rectangular partition of
sufficient width detects each forbidden shift. Cancel the finite products before passing
to any sum.

**Size.** S.

### 7.2. One argument.

**Statement.** Define
$$
{}_pF_q(A;B;X)=\sum_{k\ge0}\frac1{k!}
  \sum_{|\kappa|=k}w_\kappa(A;B)C_\kappa(X).
$$
Outside the convergence domain the series is understood formally.
The constant term is one and the linear term is
$(\prod a_i/\prod b_j)\mathrm{tr}\,X$.
The cases $\,{}_0F_0$ and $\,{}_1F_0$ give the exponential and binomial
functions of 6.4. The eigenvalues can also be complex.

**Lean shape.**

```lean
theorem pfq_linear (hb : Regular θ B) (X : V) :
    term A B X 1 = A.prod / B.prod * tr X := by sorry
```

**Present.** Mathlib `ordinaryHypergeometric_zero` gives the scalar Gauss value. TauCeti
`deriv_ordinaryHypergeometric_zero` gives its linear coefficient. DLMF
`matrixHypergeometricPFQ` defines the one-argument series,
`matrixHypergeometricPFQ_zero` gives one at zero and `matrixHypergeometricPFQ_conj`
gives orthogonal invariance. The general linear term and the two matrix identifications
in 6.4 remain.

**Route.** Enumerate the part of weight one and use 5.5. Establish the degree-zero term separately.
Sum only after 7.4 or termination. Identify the empty lists and one upper parameter by
6.4.

**Size.** M.

### 7.3. Two arguments.

**Statement.** Define
$$
{}_pF_q(A;B;X,Y)=\sum_\kappa
\frac{w_\kappa(A;B)}{|\kappa|!}
\frac{C_\kappa(X)C_\kappa(Y)}{C_\kappa(I)}.
$$
This function is symmetric in $X,Y$. Taking $Y=tI$ gives the
one-argument function at $tX$. For $X\ge0$, $Y\in V$, in the
convergence regions of 7.4 it equals
$\int_K{}_pF_q(A;B;XkYk^*)dk$.

**Lean shape.**

```lean
theorem pfqTwo_average (hb : Regular θ B) (hx : PSD X)
    (hy : Region A B (radius X * radius Y)) :
    Eval dk (fun u => pfq A B (sand X (rotate u Y))) (pfqTwo A B X Y) := by sorry
```

**Present.** No two-spectrum series or orbit-averaging theorem was found. The product inside DLMF's
integrals represents one spectrum. A scalar series in two variables, such as an Appell
function, also has a different indexing rule.

**Route.** First prove the equality for every truncation by 6.2. Bound the operator norm of each
sandwich by the product of the two radii and pass to the limit uniformly. Symmetry and
scalar specialization are coefficient identities.

**Size.** M.

### 7.4. Convergence.

**Statement.** For $p\le q$ both series converge absolutely
and locally uniformly for all eigenvalues. For $p=q+1$ this holds
for $\|X\|<1$ or $\|X\|\|Y\|<1$, respectively, using maximum
absolute eigenvalue. With no nonpositive integral upper parameter,
the one-row terms on a nonzero positive semidefinite argument grow
without bound for $p>q+1$, and for $p=q+1$ if $\|X\|>1$.
Boundary values need separate conditions.

**Lean shape.**

```lean
theorem pfq_locally_uniform (hb : Regular θ B) :
    TendstoLocallyUniformlyOn (partialPFQ A B) (pfq A B) atTop {X : V ∣ Region A B (radius X)}
      := by sorry
```

**Present.** Mathlib's `radius_regularizedHGFunSeries_eq_top` and
`radius_regularizedHGFunSeries_eq_one` and TauCeti's `summable_norm_regularizedHGFun`
treat scalar series. DLMF `matrixHypergeometricPFQ_summable_of_le` and
`matrixHypergeometricPFQ_summable_of_eq_succ` give absolute summability and the sum for
real symmetric matrices. `not_summable_matrixHypergeometricPFQ_of_eq_succ` and
`not_summable_matrixHypergeometricPFQ_of_lt` exclude absolute summability outside the
indicated ranges with no nonpositive integral upper parameter. These conclusions leave
the explicit growth assertion, local uniformity, two spectra and other fields.

**Route.** Majorize zonal terms on each closed smaller ball by their values at a scalar identity.
Bound upper-to-lower factorial ratios rowwise by a polynomial times the residual
factorials. For the balanced case use the hook products to cancel factorial growth. Use
positivity at the largest eigenvalue and a compact neighborhood of its direction for a
one-row lower bound. Treat both spectra with the same majorant.

**Size.** L.

### 7.5. Termination and rank reduction.

**Statement.** An upper parameter $-N$,
$N\in\mathbb Z_{\ge0}$, restricts the sum to $\kappa_1\le N$,
hence total degree at most $mN$ in each argument. An upper
parameter $j\theta$, $0\le j<m$, restricts the length to at most
$j$. For a single argument $[x_1,\ldots,x_l,0,\ldots,0]$, $1\le l<m$,
the result is the size $l$ function on the initial block with the
same parameters. In particular a rank-one argument gives the ordinary
scalar hypergeometric function at its nonzero eigenvalue.

**Lean shape.**

```lean
theorem pfq_pad_zero {l : ℕ} [NeZero l] (hl : l ≤ m) (x : Fin l → ℝ) (hb : Regular θ B) :
    termEig θ A B (padZero hl x) k = termEig θ A B x k := by sorry
```

**Present.** Mathlib `ordinaryHypergeometricSeries_eq_zero_of_neg_nat` and TauCeti
`ordinaryHypergeometric_neg_nat_eq_sum` treat scalar termination. DLMF
`matrixHypergeometricPFQ_eq_sum_of_neg_nat` gives the real bound $mN$, and
`matrixHypergeometricPFQ_fin_one` gives the scalar series in size one. This does not
reduce a rank-one input of arbitrary size. General rank stability and truncation by
length remain.

**Route.** Show that setting the last variable to zero in the monic Jack basis preserves shorter
shapes and kills longer ones. Iterate and use the size-independent hook factor. For
parameter restrictions exhibit the first zero factor in the forbidden row or column.
Conclude equality of sums on their common domain.

**Size.** M.

### 7.6. Scalar multiples of the identity.

**Statement.** At $X=tI$ the coefficient
of $t^k$ is $\sum_{|\kappa|=k}w_\kappa C_\kappa(I)/k!$.
Thus $\,{}_1F_0(a;;tI)=(1-t)^{-ma}$ for $|t|<1$.
In general all partitions contribute even though the eigenvalues
coincide.

**Lean shape.**

```lean
theorem pfq_scalar_binomial (a : ℂ) (t : ℝ) (ht : |t| < 1) :
    pfq [a] [] (t • I) = ((1 - t : ℝ) : ℂ) ^ (-(m : ℂ) * a) := by sorry
```

**Present.** `regularizedHGFun_singleton_zero` gives the binomial evaluation in size one. The real
one-row constant `zonalPolynomialAtOne_single` supplies one family of coefficients. The
general scalar-matrix evaluation requires all shapes and the missing binomial identity.

**Route.** Use homogeneity in each weight and evaluate the determinant in 6.4. Use the real logarithm
of the positive base to combine powers. Distinguish this specialization from 7.5.

**Size.** S.

## 8. Integral transforms of the series

[Synopsis](SYNOPSIS.md#8-integral-transforms-of-the-series) · [Coverage](STRUCTURE.md#8-integral-transforms-of-the-series)

Here $(A,a)$ means adjoining $a$ to $A$. Integration changes the
parameters and transforms the argument at the same time.

**Definitions needed.**

The kernels `laplacePFQKernel` and `laplaceTwoKernel` include the factors before the
integrals in 8.1 and 8.3, respectively. `a :: A` puts the added parameter first. The finite
product is insensitive to permutation of a list. For large real parameters prove eventual
nonvanishing of every shifted denominator.

### 8.1. Laplace recurrence.

**Statement.** Let $\Re a>r$, $S>0$, $Y\ge0$.
For $p<q$, or $p=q$ and $Y<S$,
$$
\begin{aligned}
&\frac1{\Gamma_m(a)}\int_\Omega \mathrm{etr}(-SX)
    \Delta(X)^{a-h}{}_pF_q(A;B;XY)dX\\
&\qquad=\Delta(S)^{-a}{}_{p+1}F_q(A,a;B;S^{-1}Y).
\end{aligned}
$$
In particular integrating $\mathrm{etr}(XY)$ gives
$\Delta(S-Y)^{-a}$ with this normalization.

**Lean shape.**

```lean
theorem laplace_pfq (ha : Good a) (hb : Regular θ B) (hs : PD S) (hy : PSD Y)
    (hp : A.length < B.length ∨ (A.length = B.length ∧ PD (S - Y))) :
    Eval (dx.restrict Ω) (laplacePFQKernel A B a S Y) (δ S ^ (-a) * pfq (a :: A) B (sand (inv S)
      Y)) := by sorry
```

**Present.** DLMF `GeneralizedHypergeometric.Integrals` gives
`generalizedHypergeometric_laplace_integral` for scalar arguments. The real matrix
`hasIntegralOn_matrixHypergeometricPFQ_laplace` in `GeneralizedConfluence` is proved for
$-X$ inside the function and $-S^{-1}$ on the right, with $S>I$ when $p=q$. This sign
corresponds to $Y=-I$, outside 8.1. The positive product formula remains.

**Route.** Integrate the series of norms first by 6.5 at $\Re a$. Its sum is bounded by the absolute
series in 7.4 since $Y<S$ implies the scaled radius is below one. Apply termwise
integration with the original complex exponent. Finite sums require no such estimate.

**Size.** L.

### 8.2. Beta recurrence.

**Statement.** For $\Re a,\Re b>r$, $Y\in V$,
$$
\int {}_pF_q(A;B;UY)d\beta_{a,b}(U)
 ={}_{p+1}F_{q+1}(A,a;B,a+b;Y)
$$
if $p\le q$, or $p=q+1$ and $\|Y\|<1$. For a terminating series
both 8.1 and 8.2 hold without the restrictions on degree counts or
argument size, keeping the integration hypotheses.

**Lean shape.**

```lean
theorem beta_pfq (ha : Good a) (hb : Good b) (hB : Regular θ B) (hy : Region A B (radius Y)) :
    Eval dx (betaAvgKernel a b (fun U => pfq A B (sand U Y))) (pfq (a :: A) ((a + b) :: B) Y)
      := by sorry
```

**Present.** `generalizedHypergeometric_euler_integral` proves the scalar recurrence for regular
lower parameters and the appropriate beta exponents.
`hasIntegralOn_matrixHypergeometricPFQ_euler` is admitted. The zonal beta integral in
6.6 supplies individual terms.

**Route.** Use the uniform majorant on sandwiches with $0\le U\le I$ and the integrable beta weight
at real parts. Apply 6.6 and combine coefficients. For terminating inputs work directly
with the finite expansion.

**Size.** M.

### 8.3. Two-argument Laplace recurrence.

**Statement.** For $\Re a>r$, $S>0$,
$Y\ge0$, and either $p<q$ or $p=q$ with $\|S^{-1}\|\|Y\|<1$,
$$
\frac{\Delta(S)^a}{\Gamma_m(a)}
\int_\Omega\mathrm{etr}(-SX)\Delta(X)^{a-h}
     {}_pF_q(A;B;X,Y)dX
  ={}_{p+1}F_q(A,a;B;S^{-1},Y).
$$

**Lean shape.**

```lean
theorem laplace_pfqTwo (ha : Good a) (hb : Regular θ B) (hs : PD S) (hy : PSD Y)
    (hp : Region (a :: A) B (radius (inv S) * radius Y)) :
    Eval (dx.restrict Ω) (laplaceTwoKernel A B a S Y) (pfqTwo (a :: A) B (inv S) Y) := by sorry
```

**Present.** The missing two-spectrum series and its averaging relation are needed here. The signed
one-argument Laplace recurrence does not give the second matrix argument.

**Route.** Average 8.1 over the orbit of $Y$. The product bound is independent of the rotation.
Justify Fubini with the same absolute series and finish with 7.3.

**Size.** M.

### 8.4. Confluence.

**Statement.** As $t\to+\infty$,
$$
\begin{aligned}
{}_{p+1}F_q(A,t;B;X/t)&\longrightarrow {}_pF_q(A;B;X)
    &&(p\le q),\\
{}_pF_{q+1}(A;B,t;tX)&\longrightarrow {}_pF_q(A;B;X)
    &&(p\le q+1).
\end{aligned}
$$
The limits are locally uniform in the open regions of 7.4 for the
limiting function. At each partition the scaling cancels the leading
power of $t$ in $(t)_\kappa$.

**Lean shape.**

```lean
theorem pfq_upper_limit (hb : Regular θ B) (hp : A.length ≤ B.length) :
    TendstoLocallyUniformly (fun t : ℝ => fun X : V => pfq ((t : ℂ) :: A) B (t⁻¹ • X)) (pfq A B)
      atTop := by sorry
```

**Present.** DLMF `GeneralizedConfluence` proves `tendsto_matrixHypergeometricPFQ_snoc` for $p\le q$
and `tendsto_matrixHypergeometricPFQ_snoc_denom` also for $p=q+1$ inside the spectral
unit ball. These are pointwise limits as a real parameter tends to positive infinity.
The scalar versions are `generalizedHypergeometric_upper_confluence` and
`generalizedHypergeometric_lower_confluence`. Local uniformity and other fields remain.

**Route.** At fixed shape use the finite product limits. On a given ball choose a large lower cutoff
for $t$ and compare upper factors with a fixed extra numerator parameter after rescaling.
For a lower parameter absorb the reciprocal shift into a slightly larger ball inside the
limiting radius. Use uniform summable domination for both limits.

**Size.** L.

## 9. The Gauss function

[Synopsis](SYNOPSIS.md#9-the-gauss-function) · [Coverage](STRUCTURE.md#9-the-gauss-function)

**Definitions needed.**

`gauss a b c` agrees with `pfq [a,b] [c]` on the spectral ball. On $X<I$ take the
continuation from the origin, specifying agreement on overlaps and uniqueness. `pfaffArg X`
is $-X(I-X)^{-1}$. `rectangle m N` has $m$ parts all equal to $N$. `gaussEig` is the
eigenvalue function. `gaussOp` is the left side minus the right side in 9.5. Coordinate
derivatives act on a real vector with complex output. The collision value is the analytic
limit of a divided difference.

### 9.1. Euler integral.

**Statement.** Let $F(a,b;c;X)={}_2F_1(a,b;c;X)$.
For $\Re b,\Re(c-b)>r$,
$$
F(a,b;c;X)=\int\Delta(I-UX)^{-a}d\beta_{b,c-b}(U).
$$
This agrees with the series on $\|X\|<1$ and continues it to $X<I$.
On the complex tube $\Re X<I$ use the logarithm from 4.1 on
$I-U^{1/2}XU^{1/2}$.

**Lean shape.**

```lean
theorem gauss_euler (hb : Good b) (hcb : Good (c - b)) (hx : PD (I - X)) :
    Eval dx (betaAvgKernel b (c - b) (fun U => δ (I - sand U X) ^ (-a))) (gauss a b c X)
      := by sorry
```

**Present.** TauCeti `Hypergeometric.EulerIntegral` gives `intervalIntegrable_eulerIntegrand` and
`analyticOnNhd_eulerIntegral` on the scalar cut plane. DLMF
`Hypergeometric.Basic.CutPlane` gives `ordinaryHypergeometric_eq_integral`. The matrix
`hasIntegralOn_matrixHypergeometric2F1` is admitted. Tube continuation remains.

**Route.** Inside the ball use 8.2 and the binomial series. On compact subsets of the tube bound the
real part of the denominator sandwich uniformly from below. Use the logarithm in 4.1 and
differentiate under the integral to construct continuation.

**Size.** M.

### 9.2. Gauss summation.

**Statement.** If $\Re b,\Re(c-b)>r$ and
$\Re(c-a-b)>r$, then
$$
F(a,b;c;I)=\frac{\Gamma_m(c)\Gamma_m(c-a-b)}
                {\Gamma_m(c-a)\Gamma_m(c-b)}.
$$
This is the limit from $X=tI$ as $t\uparrow1$. For real $a,b>r$,
$c-b>r$, the excess condition is also necessary for finiteness.

**Lean shape.**

```lean
theorem gauss_at_one (hb : Good b) (hcb : Good (c - b)) (he : Good (c - a - b)) :
    HasSum (term [a,b] [c] I) (gamma c * gamma (c - a - b) / (gamma (c - a) * gamma (c - b)))
      := by sorry
```

**Present.** DLMF `Hypergeometric.EulerIntegral` gives `gauss_summation` and `Solutions.Connections`
gives `tendsto_ordinaryHypergeometric_left_one` in size one.
`matrixHypergeometric2F1_one` is admitted. Matrix boundary convergence, evaluation and
necessity remain.

**Route.** At $I$ evaluate the Euler integral by 3.2. For absolute convergence bound $C_\kappa(I)/k!$
by a constant times $\prod_i(1+\kappa_i)^{2\theta(m-i)}/(h)_\kappa$ from the hook
products. Gamma ratios then give a summable exponent below $-1$ in every row. Handle
terminating row factors before using ratios. Use Abel passage on the scalar radius. For
necessity use monotone convergence and divergence at the beta endpoint.

**Size.** M.

### 9.3. Pfaff and Euler transformations.

**Statement.** For $X<I$ with the
continuation from zero and admissible $c$,
$$
\begin{aligned}
F(a,b;c;X)&=\Delta(I-X)^{-a}
      F(a,c-b;c;-X(I-X)^{-1}),\\
F(a,b;c;X)&=\Delta(I-X)^{c-a-b}F(c-a,c-b;c;X).
\end{aligned}
$$
Interchanging $a,b$ gives the second Pfaff form.

**Lean shape.**

```lean
theorem gauss_pfaff (hc : Regular θ [c]) (hx : PD (I - X)) :
    gauss a b c X = δ (I - X) ^ (-a) * gauss a (c - b) c (pfaffArg X) := by sorry
```

**Present.** `Hypergeometric.Transformations` proves `pfaff_transformation` and
`euler_transformation` in the scalar domains of the series. In `Gaussian` both
`matrixHypergeometric2F1_pfaff` and `matrixHypergeometric2F1_euler` are admitted. The
Pfaff statement assumes $0<T<I/2$. The matrix identities on the continued domain remain.

**Route.** Substitute $I-U$ in 9.1 and factor the determinant using 1.5. Prove Euler by composing
Pfaff forms and exchanging the upper parameters. First identify germs coefficientwise for
all admissible parameters. Continue to $X<I$ via the differential system along the ray,
treating eigenvalue collisions by symmetric continuation.

**Size.** L.

### 9.4. Terminating summation.

**Statement.** For integral $N\ge0$ and admissible $c$,
$$
F(-N,b;c;I)=\frac{(c-b)_{(N,\ldots,N)}}{(c)_{(N,\ldots,N)}}.
$$
This identity of rational functions in the parameters does not require
the beta integral inequalities.

**Lean shape.**

```lean
theorem gauss_neg_nat_at_one (N : ℕ) (hc : Regular θ [c]) :
    pfq [-(N : ℂ),b] [c] I = shifted θ (c - b) (rectangle m N) / shifted θ c (rectangle m N)
      := by sorry
```

**Present.** TauCeti `Hypergeometric.ChuVandermonde` proves `ordinaryHypergeometric_neg_nat_one`
assuming the finite denominator is nonzero. DLMF `chu_vandermonde` proves the scalar
identity for admissible $c$. The rectangular factorial quotient for arbitrary size
remains.

**Route.** In the beta range apply 9.2 and the gamma shift. Clear denominators in the finite sum of
7.5. Polynomial identity on an open parameter set removes the beta restrictions.

**Size.** S.

### 9.5. Differential system.

**Statement.** Write $f(x)=F(a,b;c;[x])$,
$f_i=\partial_i f$, $f_{ii}=\partial_i^2 f$. For each $i$,
$$
x_i(1-x_i)f_{ii}
 +[c-r-(a+b+1-r)x_i]f_i
 +\theta\sum_{j\ne i}
  \frac{x_i(1-x_i)f_i-x_j(1-x_j)f_j}{x_i-x_j}
  =ab f .
$$
The equations characterize the symmetric analytic germ with $f(0)=1$
for admissible $c$. The quotients are stated at distinct eigenvalues
and extend by symmetry and analyticity at collisions.

**Lean shape.**

```lean
theorem gauss_system (hc : Regular θ [c]) (x : Fin m → ℝ) (hx : ∀ i, |x i| < 1)
    (hd : Function.Injective x) (i : Fin m) :
    gaussOp θ a b c (gaussEig a b c) x i = 0 := by sorry
```

**Present.** TauCeti `ordinaryHypergeometric_gaussEquation_of_norm_lt_one` gives the scalar equation.
DLMF `ordinaryHypergeometric_ode` also treats size one. DLMF defines `gaussPDEOperator`,
but `matrixHypergeometric2F1_gaussPDE` and `eq_matrixHypergeometric2F1_of_gaussPDE` are
admitted. No matrix system, collision extension or uniqueness theorem was found.

**Route.** Derive the radial equation on the distinct chamber by integration by parts in 9.1,
starting with exponents large enough to kill boundary terms. Extend the germ by
coefficient identities. Divide antisymmetric analytic numerators by the coordinate
difference. For uniqueness compare the first nonzero homogeneous difference using Jack
lowering and the excluded lower shifts.

**Size.** L.

## 10. Confluent functions

[Synopsis](SYNOPSIS.md#10-confluent-functions) · [Coverage](STRUCTURE.md#10-confluent-functions)

**Definitions needed.**

`kummer a c` uses the one-upper, one-lower series. `kummerEig` and `kummerOp` follow the
conventions of 9.5 using 10.2. `psiKernel` includes the reciprocal gamma and `psi` is its
integral over the cone. `kummerLaplace` in 10.5 includes the determinant and exponential
weights with no division by gamma. Write `etr` for the scalar exponential of the real trace,
cast to complex in integral expressions.

### 10.1. First kind.

**Statement.** Write $M(a;c;X)={}_1F_1(a;c;X)$.
For $\Re a,\Re(c-a)>r$,
$$
M(a;c;X)=\int\mathrm{etr}(UX)d\beta_{a,c-a}(U).
$$
The function is entire in the eigenvalues. Kummer's transformation
$M(a;c;X)=\mathrm{etr}(X)M(c-a;c;-X)$ holds for every admissible $c$.

**Lean shape.**

```lean
theorem kummer_transform (hc : Regular θ [c]) (a : ℂ) (X : V) :
    kummer a c X = etr X * kummer (c - a) c (-X) := by sorry
```

**Present.** Mathlib `analyticOnNhd_regularizedHGFun_of_card_le` covers scalar analyticity under
constant regularization. DLMF `Confluent` proves `kummerM_eq_euler_integral` and
`kummerM_kummer_transform` for scalar functions. The matrix
`hasIntegralOn_matrixHypergeometric1F1` and `matrixHypergeometric1F1_kummer` are
admitted. Pointwise summability alone does not give the matrix analyticity claim.

**Route.** Apply 8.2 to 6.4 and reflect the beta variable. Clear denominators at each weight to
extend the identity to all admissible parameters. Use 7.4 on complex eigenvalue polydiscs
for entireness.

**Size.** M.

### 10.2. Confluent system.

**Statement.** The limit
$F(a,t;c;X/t)\to M(a;c;X)$ gives the equations for
$f(x)=M(a;c;[x])$,
$$
x_i f_{ii}+(c-r-x_i)f_i+
     \theta\sum_{j\ne i}\frac{x_i f_i-x_j f_j}{x_i-x_j}=a f.
$$
The symmetric analytic solution normalized at zero is unique for
admissible $c$, with the convention of 9.5 at collisions.

**Lean shape.**

```lean
theorem kummer_system (hc : Regular θ [c]) (x : Fin m → ℝ) (hd : Function.Injective x)
    (i : Fin m) :
    kummerOp θ a c (kummerEig a c) x i = 0 := by sorry
```

**Present.** `tendsto_matrixHypergeometricPFQ_snoc` gives the real matrix limit in the entry. DLMF
`Confluent.Basic.KummerProperties` proves `kummerM_ode` for admissible scalar
parameters. The multivariate equations and characterization remain.

**Route.** Rescale the equations of 9.5. Obtain convergence of the first and second derivatives by
Cauchy estimates on slightly larger polydiscs using 8.4. Repeat the lowest-degree
uniqueness argument, including the collision extension.

**Size.** L.

### 10.3. Second kind.

**Statement.** For $\Re a>r$, $c\in\mathbb C$, $X>0$, put
$$
\Psi(a;c;X)=\frac1{\Gamma_m(a)}
  \int_\Omega\mathrm{etr}(-XT)\Delta(T)^{a-h}
                   \Delta(I+T)^{c-a-h}dT.
$$
It satisfies the differential equations of 10.2 on the positive
chamber. For $m=1$ it is Tricomi's $U(a,c,x)$.
If also $\Re(h-c)>r$, the integral at zero gives
$\Psi(a;c;0)=\Gamma_m(h-c)/\Gamma_m(a+h-c)$.

**Lean shape.**

```lean
theorem psi_zero (ha : Good a) (hc : Good (hC - c)) :
    Eval (dx.restrict Ω) (psiKernel a c 0) (gamma (hC - c) / gamma (a + hC - c)) := by sorry
```

**Present.** `matrixKummerPsi` and `integrableOn_matrixKummerPsi` give the integral and its
convergence for real positive definite arguments with $\Re a>r$.
`hasIntegralOn_matrixKummerPsi_mellin` is a related transform. DLMF `kummerU_laplace`
treats scalar Tricomi $U$. The matrix system and value at zero remain.

**Route.** At infinity absorb polynomial growth in an exponential with smaller positive rate. Near
the boundary use 3.1. At zero use 3.3 exactly under the stated extra condition. Prove the
system by integration by parts with cutoffs at the boundary, then continue the parameter
in its half-plane.

**Size.** L.

### 10.4. Second-kind transformation.

**Statement.** For $X>0$,
$\Re a,\Re(a+h-c)>r$,
$$
\Psi(a;c;X)=\Delta(X)^{h-c}\Psi(a+h-c;2h-c;X).
$$
In particular $\Psi(a;a+h;X)=\Delta(X)^{-a}$ directly from
10.3 for $\Re a>r$.

**Lean shape.**

```lean
theorem psi_transform (ha : Good a) (hb : Good (a + hC - c)) (hx : PD X) :
    psi a c X = δ X ^ (hC - c) * psi (a + hC - c) (2 * hC - c) X := by sorry
```

**Present.** DLMF `Confluent.BasicProperties.Continuity` proves `kummerU_kummer_transform_all` for
nonzero scalar argument. No corresponding two-parameter matrix transformation was
located. The determinant power transform in 4.3 supplies the calculation for $c=a+h$.

**Route.** Represent the power of $I+T$ by 4.3 with exponent $a+h-c$. Interchange the gamma integrals
using real-part bounds, integrate out $T$, and scale the remaining variable by $X^{1/2}$.
The case $c=a+h$ uses 4.3 directly.

**Size.** M.

### 10.5. Laplace pair.

**Statement.** For $S>0$, $Y\ge0$, $Y<S$, $\Re b>r$,
$$
\int_\Omega\mathrm{etr}(-SX)\Delta(X)^{b-h}M(a;c;XY)dX
   =\Gamma_m(b)\Delta(S)^{-b}F(a,b;c;S^{-1}Y).
$$
Thus the two upper parameters of the Gauss function play
interchangeable roles as the confluent parameter and the Laplace weight.

**Lean shape.**

```lean
theorem laplace_kummer (hc : Regular θ [c]) (hb : Good b) (hs : PD S) (hy : PSD Y)
    (hlt : PD (S - Y)) :
    Eval (dx.restrict Ω) (kummerLaplace a b c S Y) (gamma b * δ S ^ (-b) * gauss a b c (sand
      (inv S) Y)) := by sorry
```

**Present.** DLMF `Confluent.Integrals.Laplace` proves `laplace_regularizedHGFun_of_norm_lt` for the
scalar regularized functions. The common regularizing factor is $1/\Gamma(c)$. The
admitted `hasIntegralOn_matrixHypergeometric1F1_laplace` sets the weight parameter equal
to the lower parameter, giving a determinant on the right. Even that statement leaves
the independent weight $b$ open.

**Route.** Specialize 8.1 with lists $[a],[c]$ and weight $b$. Undo its gamma normalization and use
symmetry of the two numerator factors. Test with $b=c$ to recover the determinant formula.

**Size.** S.

## 11. Bessel functions and matrix convolutions

[Synopsis](SYNOPSIS.md#11-bessel-functions-and-matrix-convolutions) · [Coverage](STRUCTURE.md#11-bessel-functions-and-matrix-convolutions)

**Definitions needed.**

Use `besselJ b X` and `besselI b X` for the normalized functions in 11.1. `besselA` uses the
order convention of Herz. `besselOp` is the left side of 11.2, and `besselJEig` the symmetric
eigenvalue function. `besselLaplace` includes the Riesz density. `rectPair` is the real
rectangular trace product, and `frameProb` is the law of the first $m$ columns of a Haar
matrix. `ballLaw` is normalized on the open matrix ball. `ballSum` is the argument inside
11.6. `besselConv` integrates the resulting square-root law over both inputs. `besselK` uses
the sign of 11.8. Thus the real DLMF function $B_\nu$ corresponds to $\mathcal K_{-\nu}$.

### 11.1. First kind.

**Statement.** For admissible $b$ put
$$
\mathcal J_b(X)={}_0F_1(;b;-X),\qquad
\mathcal I_b(X)=\mathcal J_b(-X).
$$
The order convention of Herz for real matrices gives
$A_\nu(X)=\mathcal J_{\nu+h}(X)/\Gamma_m(\nu+h)$.
For $m=1$, $x>0$,
$\mathcal J_b(x)=\Gamma(b)x^{(1-b)/2}J_{b-1}(2\sqrt{x})$,
with $I_{b-1}$ in place of $J_{b-1}$ for $\mathcal I_b$.

**Lean shape.**

```lean
theorem besselA_eq (ν : ℂ) (hb : Regular θ [ν + hC]) (X : V) :
    besselA ν X = besselJ (ν + hC) X / gamma (ν + hC) := by sorry
```

**Present.** DLMF `matrixBesselA_eq_matrixHypergeometric0F1` proves the real normalization with
$b=\nu+h$. `Bessel.Basic.RegularizedSeries` gives `besselJ_eq_regularized` in one
variable. The three-field treatment of both kernels remains.

**Route.** Match the series one weight at a time by homogeneity. At size one use the ordinary Bessel
power series and its gamma factor. At $X=0$ use the series directly, without evaluating a
singular scalar prefactor.

**Size.** S.

### 11.2. Bessel system.

**Statement.** The limit $M(t;b;-X/t)\to\mathcal J_b(X)$
gives, for $f(x)=\mathcal J_b([x])$,
$$
x_i f_{ii}+(b-r)f_i+
     \theta\sum_{j\ne i}\frac{x_i f_i-x_j f_j}{x_i-x_j}=-f .
$$
For $\mathcal I_b$ the right side is $f$. Both solutions are
symmetric, entire in the eigenvalues and one at zero.

**Lean shape.**

```lean
theorem bessel_system (hb : Regular θ [b]) (x : Fin m → ℝ) (hd : Function.Injective x)
    (i : Fin m) :
    besselOp θ b (besselJEig b) x i = -besselJEig b x := by sorry
```

**Present.** `tendsto_matrixHypergeometric1F1_matrixBesselA` gives the real confluence limit in the
form $A_\nu(T)/A_\nu(0)$ and `matrixBesselA_zero` gives the denominator.
`regularized0F1_ode` is the scalar modified equation. The coupled radial systems are
missing.

**Route.** Apply the rescaling of 8.4 to 10.2. Use complex compact convergence for derivatives.
Replacing $x$ by $-x$ changes the sign, and the zero coefficient fixes both
normalizations.

**Size.** M.

### 11.3. Laplace characterization.

**Statement.** For $\Re b>r$, $S>0$, $Y\ge0$,
$$
\int_\Omega\mathrm{etr}(-SX)\mathcal J_b(XY)R_b(dX)
     =\Delta(S)^{-b}\mathrm{etr}(-S^{-1}Y).
$$
For $\mathcal I_b$ the sign in the last exponential is positive.
The identity determines the continuous kernel as a function of $X$.

**Lean shape.**

```lean
theorem laplace_besselJ (hb : Good b) (hs : PD S) (hy : PSD Y) :
    Eval (dx.restrict Ω) (besselLaplace b S Y) (δ S ^ (-b) * etr (-sand (inv S) Y)) := by sorry
```

**Present.** `generalizedHypergeometric_laplace_integral` specializes to the scalar Bessel transform
at unit rate. The matrix `hasIntegralOn_matrixBesselA_laplace` is admitted. The signed
recurrence of 8.1 would also require the unproved matrix exponential identification to
yield the exponential kernel.

**Route.** Use 6.5 and cancel the matching lower parameter in each term. Majorize by the
corresponding positive exponential series with real-part weight. Insert or remove the
alternating sign. Apply 4.1 for uniqueness and use continuity to pass from almost
everywhere to everywhere.

**Size.** M.

### 11.4. Sonine integral.

**Statement.** For $\Re b,\Re u>r$ and $Y\ge0$,
$$
\mathcal J_{b+u}(Y)=\int\mathcal J_b(UY)d\beta_{b,u}(U).
$$
In particular for real $b,u>r$ this is a probability average.
The same formula holds for the modified function.

**Lean shape.**

```lean
theorem sonine (hb : Good b) (hu : Good u) (hy : PSD Y) :
    Eval dx (betaAvgKernel b u (fun U => besselJ b (sand U Y))) (besselJ (b + u) Y) := by sorry
```

**Present.** DLMF `intervalIntegrable_and_integral_regularized0F1_beta` in
`GeneralizedHypergeometric.Integrals` gives the scalar shift with arbitrary complex
argument. `besselJ_sonine_angular` gives the angular version. The matrix beta average is
missing.

**Route.** Use 8.2 for the empty upper list and lower list $[b]$. Cancel the matching shifted
factorial using 7.1. Apply the same computation with opposite sign to the modified kernel.

**Size.** S.

### 11.5. Stiefel integral.

**Statement.** With $Q$ as in 2.5 and
$A\in\mathbb F^{l\times m}$,
$$
\int e^{i\langle A,Q\rangle}dQ=\mathcal J_{l\theta}(A^*A/4),
\qquad
\int e^{\langle A,Q\rangle}dQ=\mathcal I_{l\theta}(A^*A/4),
$$
where $\langle A,Q\rangle=\Re\mathrm{Tr}(A^*Q)$.
In particular $|\mathcal J_{l\theta}(X)|\le1$ for $X\ge0$.

**Lean shape.**

```lean
theorem stiefel_fourier {l : ℕ} (hl : m ≤ l) (A : Rect l) :
    Eval frameProb (fun Q => Complex.exp (Complex.I * rectPair A Q)) (besselJ (l * θ) ((1 / 4 :
      ℝ) • gram A)) := by sorry
```

**Present.** DLMF `SphericalHarmonics.FourierBessel` proves `integral_sphere_exp_mul_harmonic` for
dimension at least two and complex frequency. Degree zero gives the one-column real
Stiefel integral after normalization by sphere area. The square orthogonal-group
statement `integral_expTrace_orthogonal` is admitted. General frame averages and the
matrix bound remain.

**Route.** Compute the rectangular Gaussian Fourier integral with a variable positive rate. Insert
2.5 and compare with 11.3 by uniqueness, tracking the factor $1/4$. Continue the scalar
frequency to imaginary values by compactness. Use the triangle inequality for the bound.

**Size.** L.

### 11.6. Product formula.

**Statement.** Put $\eta=d(m-\tfrac12)+1$.
For real $b>\eta-1$ let $d\mu_b(V)$ be probability measure
proportional to $\Delta(I-V^*V)^{b-\eta}dV$ on the matrix ball
$V^*V<I$ in $\mathbb F^{m\times m}$. For $R,S\ge0$,
$$
\mathcal J_b(R^2)\mathcal J_b(S^2)
=\int\mathcal J_b(R^2+S^2+RVS+SV^*R)d\mu_b(V).
$$

**Lean shape.**

```lean
theorem bessel_product (hb : η - 1 < t) (hx : PSD X) (hy : PSD Y) :
    Eval (ballLaw t) (fun W => besselJ t (ballSum X Y W)) (besselJ t (sq X) * besselJ t (sq Y))
      := by sorry
```

**Present.** The matrix-ball beta weight and the positive Bessel product have no matching theorem.
Scalar addition and Sonine formulas lack this probability convolution.

**Route.** For integer frame dimensions at least $2m$, integrate two independent frames and derive
the density of their overlap. Extend in the index by bounded holomorphic uniqueness on a
right half-plane after removing the normalization. Prove the required growth bound
explicitly. Integer agreement alone is insufficient.

**Size.** L.

### 11.7. Bessel convolution.

**Statement.** For real $b>d(m-1/2)$ and $R,S\ge0$, with $V$ of law $\mu_b$ in 11.6, the law of
$(R^2+S^2+RVS+SV^*R)^{1/2}$ defines the convolution of point
masses at $R,S$. It extends by integration to an associative,
commutative probability convolution on $\overline\Omega$ with identity
$\delta_0$. Its bounded characters are
$R\mapsto\mathcal J_b(RT^2R/4)$, $T\ge0$. Averaging over conjugacy
classes gives a convolution on ordered nonnegative eigenvalues, with
characters of Dunkl–Bessel type for the root system $B_m$. The
multiplicities for the short and long roots are $b-r-1/2$ and
$\theta$, respectively.

**Lean shape.**

```lean
theorem besselConv_assoc (hb : η - 1 < t) (μ ν ξ : ProbabilityMeasure ClosedCone) :
    besselConv t (besselConv t μ ν) ξ = besselConv t μ (besselConv t ν ξ) := by sorry
```

**Present.** Neither a matrix Bessel hypergroup nor its dual and spectral quotient was found. The
additive convolution of 4.4 uses a different operation.

**Route.** Push the ball law through the positive square root. Show that the proposed characters
multiply by 11.6 and separate finite measures by the Gaussian transform in 11.3. Deduce
associativity by separation. For completeness establish inversion and determine the dual.
Average on spectra and compare the two-argument series with the type B expansion.

**Size.** L.

### 11.8. Second kind.

**Statement.** Use the following normalization of the cone
$K$-Bessel integral for $X>0$, $\nu\in\mathbb C$,
$$
\mathcal K_\nu(X)=\int_\Omega
    \mathrm{etr}(-T-XT^{-1})\Delta(T)^\nu d_*T.
$$
It is entire in $\nu$ and satisfies
$\mathcal K_\nu(X)=\Delta(X)^\nu\mathcal K_{-\nu}(X)$.
For size one this is $2x^{\nu/2}K_\nu(2\sqrt x)$.

**Lean shape.**

```lean
theorem besselK_reflect (ν : ℂ) (hx : PD X) :
    besselK ν X = δ X ^ ν * besselK (-ν) X := by sorry
```

**Present.** `integrableOn_matrixBesselB` and `matrixBesselB_neg` give real convergence and
reflection. DLMF places the argument on the linear term in the exponential, so
$B_\nu(X)=\mathcal K_{-\nu}(X)$ by inversion. Its factor $\Delta(X)^{-\nu}$ is
consistent with the synopsis. `Bessel.KIntegralRep` gives `besselK_eq_integral_schlafli`
on a sector containing the positive ray. Entire dependence for general cones remains.

**Route.** Use invariance under inversion followed by congruence with $X^{1/2}$. For compact order
sets absorb both determinant tails into the two exponential factors, then differentiate
under the integral. The substitution interchanges the synopsis sign and the DLMF sign.

**Size.** M.

### 11.9. Two scales and Mellin integral.

**Statement.** For $A,B>0$,
$$
\int_\Omega\mathrm{etr}(-AT-BT^{-1})\Delta(T)^\nu d_*T
  =\Delta(A)^{-\nu}\mathcal K_\nu(AB).
$$
For $\Re s,\Re(s+\nu)>r$,
$$
\int_\Omega\mathcal K_\nu(X)\Delta(X)^s d_*X
   =\Gamma_m(s)\Gamma_m(s+\nu).
$$

**Lean shape.**

```lean
theorem mellin_besselK (hs : Good s) (hv : Good (s + ν)) :
    Eval dStar (fun X => besselK ν X * δ X ^ s) (gamma s * gamma (s + ν)) := by sorry
```

**Present.** DLMF `Bessel.KMellin` gives `besselK_mellin` for $|\Re\nu|<\Re\mu$. The scalar Mellin
formula uses $\mu=2s+\nu$ and the argument $2\sqrt{x}$. The free matrix scales and cone
Mellin integral remain.

**Route.** For the two-scale integral replace $T$ by the congruence of a new variable by $A^{-1/2}$.
For Mellin integration reverse order after evaluating the positive double integral at the
real parts. Apply 4.3 twice.

**Size.** M.

## 12. Hankel transforms and Laguerre polynomials

[Synopsis](SYNOPSIS.md#12-hankel-transforms-and-laguerre-polynomials) · [Coverage](STRUCTURE.md#12-hankel-transforms-and-laguerre-polynomials)

**Definitions needed.**

`ConeL2 t` denotes complex $L^2(R_t)$, `hankelL2 t` its proposed continuous linear extension
and `radialHankel` the pointwise integral. `rectFourier` uses the unscaled negative imaginary
phase. Define `laguerre t κ` by the finite expansion as a complex-valued polynomial with real
values for real $t>r$, and `laguerreFn t κ` by the complex $L^2$ class of the scaled
exponential product. Establish square integrability before forming the class.

### 12.1. Hankel transform.

**Statement.** For real $b>2r+1$ and continuous
compactly supported $f$ on $\Omega$ put
$$
\mathcal H_b f(Y)=\int_\Omega\mathcal J_b(XY)f(X)R_b(dX).
$$
It extends to a unitary involution on $L^2(\Omega,R_b)$.
The kernel is symmetric and 11.3 gives
for $f_S(X)=\mathrm{etr}(-SX)$ with $S>0$,
$$
(\mathcal H_b f_S)(Y)=\Delta(S)^{-b}\mathrm{etr}(-S^{-1}Y).
$$

**Lean shape.**

```lean
theorem exists_hankel (hb : 2 * r + 1 < t) :
    ∃ U : ConeL2 t ≃ₗᵢ[ℂ] ConeL2 t, Function.Involutive U ∧ RepresentsHankel t U := by sorry
```

**Present.** The scalar Gaussian image follows in the equivalent Bessel integral form of
`generalizedHypergeometric_laplace_integral` at unit rate. Mathlib Fourier inversion and
Plancherel are ingredients. No cone $L^2$ involution or unitarity theorem was found.

**Route.** Here `RepresentsHankel` requires agreement almost everywhere with the integral for every
continuous compactly supported input. Use positive-rate exponentials as a dense family by
Laplace uniqueness. Their images from 11.3 preserve Gram matrices by the determinant law
for inverse sums. Extend by isometry, then identify the integral on compactly supported
inputs by testing against exponentials, with an absolute kernel bound.

**Size.** L.

### 12.2. Rectangular Fourier transform.

**Statement.** Let $l\ge m$, $b=l\theta$.
For $F(A)=f(A^*A)$ integrable on $\mathbb F^{l\times m}$,
$$
\int F(A)e^{-i\langle A,B\rangle}dA
  =\pi^{dlm/2}\int_\Omega f(X)
        \mathcal J_b(XB^*B/4)R_b(dX).
$$
This formula also defines the radial transform at the discrete
indices below the sufficient bound in 12.1.

**Lean shape.**

```lean
theorem fourier_gram {l : ℕ} (hl : m ≤ l) (hf : Integrable (fun A : Rect l => f (gram A)))
    (B : Rect l) :
    rectFourier (fun A => f (gram A)) B = (π : ℂ) ^ ((d * l * m : ℕ) / (2 : ℂ)) * radialHankel
      (l * θ) f ((1 / 4 : ℝ) • gram B) := by sorry
```

**Present.** `fourierInv_radial_mul_surface_harmonic` in `SphericalHarmonics.FourierBessel` treats
the real one-column case in dimension at least two, with the opposite sign and $2\pi$ in
the Fourier convention. The degree-zero angular factor is constant. The rectangular
matrix kernel and volume factor remain.

**Route.** Use 2.5 to separate the angular integral, apply 11.5 and absorb the gamma constant in
$R_b$. Convert the Fourier sign and frequency once. The bounded angular kernel justifies
Fubini without the index restriction in 12.1.

**Size.** M.

### 12.3. Laguerre polynomials.

**Statement.** For real $b>r$ define
$$
L_\kappa^b(X)=(b)_\kappa
    \sum_{\mu\subseteq\kappa}\binom{\kappa}{\mu}
    \frac{(-1)^{|\mu|}\Phi_\mu(X)}{(b)_\mu}.
$$
The leading homogeneous part is $(-1)^{|\kappa|}\Phi_\kappa(X)$,
and $L_\kappa^b(0)=(b)_\kappa$. In size one this is
$k!L_k^{(b-1)}(x)$ in the classical Laguerre convention.

**Lean shape.**

```lean
theorem laguerre_zero (ht : r < t) (κ : Shape m k) :
    laguerre t κ 0 = shifted θ t κ := by sorry
```

**Present.** DLMF `OrthogonalPolynomials.Classical` gives
`laguerreExtended_eq_gamma_mul_regularized`. The usual scalar polynomial has index $b-1$
and needs the factor $k!$ here. `matrixLaguerreL` uses a single degree parameter. No
general partition-indexed polynomial was found.

**Route.** Evaluate the finite expansion using 6.3 at weights zero and $k$. Homogeneity isolates the
top component and the constant term. At rank one compare coefficients with the scalar
polynomial, retaining $k!$.

**Size.** S.

### 12.4. Laplace image.

**Statement.** For $b>r$, $S>0$,
$$
\int_\Omega\mathrm{etr}(-SX)L_\kappa^b(X)R_b(dX)
    =(b)_\kappa\Delta(S)^{-b}\Phi_\kappa(I-S^{-1}).
$$
In particular all positive-degree polynomials have mean zero for
the gamma probability measure $\mathrm{etr}(-X)R_b(dX)$.

**Lean shape.**

```lean
theorem laplace_laguerre (ht : r < t) (hs : PD S) (κ : Shape m k) :
    Eval (rieszMeasure t) (fun X => etr (-sand S X) * laguerre t κ X) (shifted θ t κ * δ S ^
      (-(t : ℂ)) * phi κ (I - inv S)) := by sorry
```

**Present.** DLMF `OrthogonalPolynomials.Integrals.LaguerreFractional` proves
`laguerrePolynomialL_laplace_transform` with scalar exponent $b-1$ and Laplace variable
$S-1$. The general spherical factor and matrix mean remain.

**Route.** Insert the finite expansion and apply 6.5 to each shape. Cancel only nonzero shifted
factorials. Apply the translation identity at $-S^{-1}$ and specialize $S=I$.

**Size.** M.

### 12.5. Orthogonality.

**Statement.** For real $b>r$,
$$
\int_\Omega L_\kappa^b(X)L_\lambda^b(X)
   \mathrm{etr}(-X)R_b(dX)
  =\mathbf1_{\kappa=\lambda}\frac{|\kappa|!(b)_\kappa}{C_\kappa(I)}.
$$
The polynomials form an orthogonal basis of the invariant subspace of
the corresponding $L^2$ space.

**Lean shape.**

```lean
theorem laguerre_norm (ht : r < t) (κ : Shape m k) :
    Eval (gammaLaw t I) (fun X => (laguerre t κ X) ^ 2) (k.factorial * shifted θ t κ / zonal κ
      I) := by sorry
```

**Present.** `laguerrePolynomialL_orthogonal` gives scalar orthogonality for distinct indices and
exponent greater than $-1$. The matrix squared norms and invariant completeness remain.

**Route.** Test 12.4 against the generating exponential and compare homogeneous components. For
shapes of equal weight use orthogonality of distinct polynomial summands in the Fischer
pairing. Compute the norm from the reproducing kernel. Prove density by Laplace
uniqueness, then average to obtain radial density.

**Size.** L.

### 12.6. Hankel eigenfunctions.

**Statement.** For $b>2r+1$ put
$\ell_\kappa^b(X)=\mathrm{etr}(-X)L_\kappa^b(2X)$.
These form an orthogonal basis of the $K$-invariant part of
$L^2(\Omega,R_b)$ and
$\mathcal H_b\ell_\kappa^b=(-1)^{|\kappa|}\ell_\kappa^b$.

**Lean shape.**

```lean
theorem hankel_laguerre (ht : 2 * r + 1 < t) (κ : Shape m k) :
    hankelL2 t (laguerreFn t κ) = ((-1 : ℂ) ^ k) • laguerreFn t κ := by sorry
```

**Present.** `OrthogonalPolynomials.Integrals.LaguerreHankel` proves
`integral_laguerreExtended_hankel` with the scalar eigenvalue $(-1)^k$ in rescaled
variables. The matrix basis and its spectral decomposition are missing.

**Route.** Pair with all positive-rate exponentials. Apply 12.1 and 12.4 with the shifted rate and
use homogeneity at the reflected argument. Transport the basis of 12.5 by dilation and
multiplication by the exponential, accounting for the constant in its norm.

**Size.** M.

### 12.7. Rectangular partitions.

**Statement.** For $\kappa=(N,\ldots,N)$,
$N\ge0$ integral, $b>r$ real, $\Phi_\kappa(X)=\Delta(X)^N$ and
$$
L_\kappa^b(X)=(b)_\kappa M(-N;b;X).
$$
This is the terminating confluent series of total degree $mN$.

**Lean shape.**

```lean
theorem laguerre_rectangle (ht : r < t) (N : ℕ) (X : V) :
    laguerre t (rectangle m N) X = shifted θ t (rectangle m N) * kummer (-(N : ℂ)) t X
      := by sorry
```

**Present.** TauCeti `Schur.FullColumns` proves
`diagramSchurPoly_eq_prod_X_pow_mul_of_rowLen_eq_add`, the full-column factorization for
the complex Schur case. DLMF gives the scalar terminating relation in 12.3. Its
`matrixLaguerreL` with parameters $b-h,N$ defines the gamma-ratio side directly.
Equality to the partition construction remains.

**Route.** For a rectangle all successive differences vanish except the last. Compare 6.3 for
$\Delta(I+X)^N$ with the terminating binomial series of 6.4. Substitute the coefficients
in 12.3.

**Size.** M.

## 13. Unitary integrals and determinants

[Synopsis](SYNOPSIS.md#13-unitary-integrals-and-determinants) · [Coverage](STRUCTURE.md#13-unitary-integrals-and-determinants)

Here $\mathbb F=\mathbb C$, so $\alpha=1$ and $\theta=1$.
The Vandermonde $D$ has the orientation fixed in 2.3.

**Definitions needed.**

Use `schur` for the real evaluation of the Schur polynomial and `vand` for $D$ with
decreasing column degrees. `supAbs` is the largest absolute coordinate. `pfqEig` is the
eigenvalue expansion, and `scalarPFQMatrix` has the shifted scalar entries in 13.2.
`orbitalExp` is the integrand of 13.3 and `hcizDet` its full quotient. `detPair f g` is the
product of determinants with sample points indexing columns. `momentMatrix μ f g` integrates
the products without complex conjugation.

### 13.1. Schur polynomials.

**Statement.** With $H_\kappa$ the ordinary hook
product, $C_\kappa=|\kappa|!s_\kappa/H_\kappa$, where
$$
s_\kappa(x)=\frac{\det[x_i^{\kappa_j+m-j}]_{i,j=1}^m}{D(x)},
\qquad s_\kappa(I)=\frac{(m)_\kappa}{H_\kappa}.
$$
The quotient extends polynomially at coincident eigenvalues.

**Lean shape.**

```lean
theorem schur_at_one (κ : Shape m k) :
    schur κ (fun _ => 1) = shiftedReal 1 m κ / hook 1 κ := by sorry
```

**Present.** TauCeti `Schur.Bialternant` proves `diagramSchurPoly_mul_alternant` and
`schurPoly_mul_alternant` as polynomial identities, including collisions.
`eval_one_schurPoly_eq_card_boundedSSYT` counts tableaux.
`RepresentationTheory.ClassicalGroups.HookContent` gives
`weylDimension_weightOfShape_eq_prod_div`. Mathlib `Matrix.det_vandermonde` supplies the
denominator with columns in increasing degree. The link to the trace-normalized complex
$C_\kappa$ remains.

**Route.** Specialize the monic basis at parameter one by the alternant eigenvalue computation. Apply
the ordinary hook and content counts to the tableau evaluation. Cancel the two Vandermonde
orientation signs before converting to the zonal scale.

**Size.** M.

### 13.2. Determinant of scalar functions.

**Statement.** For $p\le q$, or $p=q+1$
with $\|X\|<1$,
$$
{}_pF_q(A;B;[x])=
  \frac{\det[x_i^{m-j}{}_pF_q(A-j+1;B-j+1;x_i)]_{i,j=1}^m}{D(x)}.
$$
The functions inside the determinant are scalar and each shift applies
to every parameter in its list. At repeated eigenvalues take the
continuous limit, equivalently confluent rows of derivatives in both
numerator and Vandermonde determinant.

**Lean shape.**

```lean
theorem pfq_det (x : Fin m → ℝ) (hb : Regular 1 B) (hx : Region A B (supAbs x))
    (hd : Function.Injective x) :
    vand x * pfqEig 1 A B x = (scalarPFQMatrix A B x).det := by sorry
```

**Present.** The bialternant identity, scalar hypergeometric functions and TauCeti
`LinearAlgebra.Matrix.ConfluentVandermonde` supply ingredients. No determinant with the
shifted parameter lists or collision prescription for the matrix series was located.

**Route.** Insert 13.1 and change indices to the strictly decreasing exponents $\kappa_j+m-j$. Apply
finite Cauchy–Binet before taking limits. Bound the minors by scalar absolutely convergent
series. For repeated nodes take divided differences in both determinants and then limits.

**Size.** L.

### 13.3. Harish-Chandra–Itzykson–Zuber integral.

**Statement.** For real spectra
$x,y$ with distinct entries in each and $t\ne0$ real, put
$M_0=m(m-1)/2$. Then
$$
\begin{aligned}
\int_{U(m)}e^{t\,\mathrm{tr}([x]k[y]k^*)}dk
 &={}_0F_0(;;t[x],[y])\\
 &=\frac{\prod_{j=1}^{m-1}j!}{t^{M_0}}
   \frac{\det[e^{t x_i y_j}]}{D(x)D(y)}.
\end{aligned}
$$
The integral gives the continuous extension to collisions and has
value one at $t=0$.

**Lean shape.**

```lean
theorem unitary_exp (x y : Fin m → ℝ) (hx : Function.Injective x) (hy : Function.Injective y)
    (ht : t ≠ 0) :
    Eval dk (orbitalExp t x y) (hcizDet t x y) := by sorry
```

**Present.** Unitary Haar integration, character theory and the Vandermonde determinant are
available. No orbital exponential evaluation with its factorial constant and confluent
limits was found.

**Route.** Use 7.3 with empty lists and 6.4. Insert the Schur alternants and the identity
specialization. Cauchy–Binet gives the exponential determinant. Recover the power of $t$
from the minimal total degree. Compact averaging gives continuity through every collision.

**Size.** L.

### 13.4. Andréief identity.

**Statement.** On a measure space with measure $\mu$,
suppose each $f_i g_j$ is integrable. Then
$$
\int\det[f_i(x_j)]\det[g_i(x_j)]\prod_{j=1}^m d\mu(x_j)
     =m!\det\left[\int f_i(x)g_j(x)d\mu(x)\right].
$$
In particular the integral of $D(x)^2$ against a product of identical
positive measures is $m!$ times the determinant of their moment matrix
of orders $i+j-2$, provided the moments through $2m-2$ exist.

**Lean shape.**

```lean
theorem integral_det_mul_det {E : Type*} [MeasurableSpace E] (μ : Measure E) [SigmaFinite μ]
    (f g : Fin m → E → ℂ) (hfg : ∀ i j, Integrable (fun x => f i x * g j x) μ) :
    Eval (Measure.pi (fun _ : Fin m => μ)) (detPair f g) (m.factorial * (momentMatrix μ f
      g).det) := by sorry
```

**Present.** Mathlib has finite determinant expansion and product integration, including
`Matrix.det_apply` and `MeasureTheory.integral_fintype_prod_eq_prod`. The integrated
determinant product and its moment specialization remain.

**Route.** Expand both determinants into finite permutation sums. Each product separates into
integrable factors. Regroup by the relative permutation and specialize to monomials. The
product-measure target uses sigma-finiteness. For arbitrary measures formulate the
integral by successive integrations or restrict to the countable union of finite-measure
level sets of the products.

**Size.** M.

## 14. Matrix distributions and latent roots

[Synopsis](SYNOPSIS.md#14-matrix-distributions-and-latent-roots) · [Coverage](STRUCTURE.md#14-matrix-distributions-and-latent-roots)

The scale in this section gives a standard gamma density with exponential
factor $\mathrm{etr}(-X)$. In the usual real Wishart convention with
covariance $\Sigma$ the scale below is $2\Sigma$.

**Definitions needed.**

Use measures on the ambient matrix space, supported on the indicated cone or interval.
`gammaLaw`, `noncentralLaw` and `betaLaw` use the densities in 14.1, 14.3 and 6.6. Require
positivity and unit mass before treating a measure as a probability. `sumRatio` is the pair
in 14.4, extended measurably off its full-measure domain. `randomSpectrum` composes ordered
eigenvalues with independent uniform permutation. `gammaEigenDensity` is the nonnegative
extended-real density in 14.5. `gammaIntervalValue` is the whole expression in 14.6.
`projectionLaw` is the pushforward of `dk` by conjugation of `standardProjection`.

### 14.1. Gamma and Wishart laws.

**Statement.** For $a>r$ real and $C>0$ the law
$$
dP_{a,C}(X)=\Delta(C)^{-a}\mathrm{etr}(-C^{-1}X)R_a(dX)
$$
has Laplace transform $\Delta(I+CS)^{-a}$ for $S\ge0$.
If $A\in\mathbb F^{l\times m}$ has density proportional to
$\mathrm{etr}(-A^*A)$, $C^{1/2}A^*AC^{1/2}$ has this law for
$a=l\theta$. The formula with the singular measure of 3.7 covers
$l<m$ as well.

**Lean shape.**

```lean
theorem gammaLaw_laplace (ht : r < t) (hc : PD C) (hs : PSD S) :
    Eval (gammaLaw t C) (fun X => Complex.exp (-pair S X)) (δ (I + sand C S) ^ (-(t : ℂ)))
      := by sorry
```

**Present.** TauCeti `Wishart.Basic` and `Wishart.Nonsingular` give the Gram and density models.
`wishartGramMeasure_eq_nonsingularWishartMeasure` in `Agreement` relates them for
integral degrees in the full-rank range. `Transforms` proves
`integral_exp_neg_trace_mul_wishartGramMeasure` and
`integral_exp_neg_trace_mul_nonsingularWishartMeasure`. The Gram result includes
singular real samples. Other fields and identification with continued Riesz measures
remain.

**Route.** Use 4.3 at rate $C^{-1}+S$ and simplify the determinant. At integral frame dimensions
compute the same transform row by row. Compare by uniqueness, including singular matrices
via 3.7. Prove normalization at $S=0$ before packaging a probability measure.

**Size.** L.

### 14.2. Zonal moments.

**Statement.** For $X$ of law $P_{a,C}$ with $a>r$ and
$Y\ge0$,
$$
\mathbb E C_\kappa(XY)=(a)_\kappa C_\kappa(CY),\qquad
\mathbb E\Delta(X)^s=\Delta(C)^s\frac{\Gamma_m(a+s)}{\Gamma_m(a)}
\quad(\Re(a+s)>r).
$$
In particular $\mathbb E X=aC$.

**Lean shape.**

```lean
theorem gammaLaw_zonal (ht : r < t) (hc : PD C) (hy : PSD Y) (κ : Shape m k) :
    Eval (gammaLaw t C) (fun X => zonal κ (sand X Y)) (shifted θ t κ * zonal κ (sand C Y))
      := by sorry
```

**Present.** TauCeti `Wishart.Moments` gives `integral_id_nonsingularWishartMeasure`.
`Wishart.Determinant` gives `integral_rpow_det_nonsingularWishartMeasure` for real
$s>r-a$. DLMF 6.5 gives an unnormalized real zonal integral at $Y=I$. General zonal
moments and complex determinant moments across fields remain.

**Route.** Take rate $C^{-1}$ in 6.5 and divide by the normalizer of 14.1. Test the first moment on
rank-one forms. For complex determinant powers shift $t$ to $t+s$ in 4.3 and check
absolute integrability with $t+\Re s$.

**Size.** M.

### 14.3. Noncentral law.

**Statement.** For $a>r$ and $H\ge0$ the probability law
$$
\mathrm{etr}(-X-H)\mathcal I_a(XH)R_a(dX)
$$
has Laplace transform
$\Delta(I+S)^{-a}\mathrm{etr}(-H+H(I+S)^{-1})$ for $S\ge0$.
In the rectangular model with $a=l\theta$, replacing $A$ by $A+B$
in the Gram matrix at unit scale gives $H=B^*B$.

**Lean shape.**

```lean
theorem noncentral_laplace (ht : r < t) (hh : PSD H) (hs : PSD S) :
    Eval (noncentralLaw t H) (fun X => Complex.exp (-pair S X)) (δ (I + S) ^ (-(t : ℂ)) *
      Complex.exp (-tr H + pair H (inv (I + S)))) := by sorry
```

**Present.** TauCeti `NoncentralChiSquared.Gaussian` and `Transforms` give
`map_norm_sq_multivariateGaussian_noncentral` and `mgf_id_noncentralChiSquaredMeasure`
for the scalar model after scaling by two. The noncentral matrix density, transform and
shifted Gram law remain.

**Route.** Use the modified kernel of 11.3 at $I+S$. Positivity comes from the series, normalization
from $S=0$. Complete squares in the shifted rectangular Gaussian and compare transforms.
Check $H=0$ against 14.1.

**Size.** M.

### 14.4. Beta law and independence.

**Statement.** Let $X,Y$ be independent with
laws $P_{a,C},P_{b,C}$, $a,b>r$. Then $T=X+Y$ has law $P_{a+b,C}$
and $T^{-1/2}XT^{-1/2}$ is independent of $T$ with law
$d\beta_{a,b}$. At unit scale $Y^{-1/2}XY^{-1/2}$ has density
$\Delta(U)^{a-h}\Delta(I+U)^{-a-b}/B_m(a,b)$ on $\Omega$.

**Lean shape.**

```lean
theorem gamma_sum_ratio (ha : r < a₀) (hb : r < b₀) (hc : PD C) :
    Measure.map sumRatio ((gammaLaw a₀ C).prod (gammaLaw b₀ C)) = (gammaLaw (a₀ + b₀) C).prod
      (betaLaw a₀ b₀) := by sorry
```

**Present.** TauCeti `Wishart.CharFun` gives
`nonsingularWishartMeasure_conv_nonsingularWishartMeasure` at common scale. `Gamma.Beta`
gives `map_div_add_prod_gammaMeasure` and `indepFun_div_add_gammaMeasure`, and
`BetaPrime.Gamma` gives `map_div_gammaMeasure` in size one. Matrix beta independence and
both quotient distributions remain.

**Route.** Use the linear coordinates $(T,X)$, then apply the congruence Jacobian to $X$ for fixed
$T$. Factor the joint density using 3.2. For the second kind condition on $Y$, scale $X$
by $Y^{1/2}$ and use 4.3.

**Size.** L.

### 14.5. Joint eigenvalue density.

**Statement.** For $a>r$ the unordered
eigenvalues of $P_{a,C}$ in random uniform order have density on
$(0,\infty)^m$
$$
\frac{c_m|D(x)|^d\prod_i x_i^{a-h}}{\Gamma_m(a)\Delta(C)^a}
   {}_0F_0(;;-[x],C^{-1}).
$$
At $C=I$ the last factor is $e^{-\sum_i x_i}$. For the beta law
the corresponding density on $(0,1)^m$ is
$c_m|D(x)|^d\prod_i x_i^{a-h}(1-x_i)^{b-h}/B_m(a,b)$.

**Lean shape.**

```lean
theorem gamma_spectrum (ht : r < t) (hc : PD C) :
    randomSpectrum (gammaLaw t C) = volume.withDensity (gammaEigenDensity t C) := by sorry
```

**Present.** TauCeti `Wishart.LowDimension` gives the size-one law as scaled chi-square in
`map_symmetricFinOneEquiv_nonsingularWishartMeasure`. DLMF's Selberg and Laguerre
integrals normalize eigenvalue weights. TauCeti has the real matrix density. The general
spectral pushforward and its orbital average remain.

**Route.** Test against bounded measurable functions symmetrized over permutations. Apply 2.3 and
evaluate the angular factor by 7.3. Apply the same disintegration to the invariant beta
density. Check total mass before passing to the ordered chamber.

**Size.** L.

### 14.6. Largest root.

**Statement.** For $X$ of law $P_{a,C}$ with $a>r$,
and $T>0$,
$$
\Pr(X<T)=\frac{\Gamma_m(h)}{\Gamma_m(a+h)}
    \left(\frac{\Delta(T)}{\Delta(C)}\right)^a
    M(a;a+h;-T^{1/2}C^{-1}T^{1/2}).
$$
Taking $T=tI$, $t>0$, gives the distribution function of
$\lambda_{\max}(X)$.

**Lean shape.**

```lean
theorem gamma_interval (ht : r < t) (hc : PD C) (hy : PD Y) :
    ((gammaLaw t C).real (interval 0 Y) : ℂ) = gammaIntervalValue t C Y := by sorry
```

**Present.** The real Wishart measure and `matrixHypergeometric1F1` are available separately. The
matrix interval probability and its largest-root specialization are missing.

**Route.** Scale the event by $Y^{-1/2}$ and apply 10.1 with the second beta shape $h$. For $Y=uI$
use the spectral order. The boundary has zero measure by the determinant polynomial at
fixed $u>0$.

**Size.** M.

### 14.7. Normalizing integrals on frames and subspaces.

**Statement.** On the
Stiefel space of 2.5 the density proportional to
$e^{\langle A,Q\rangle}$ has normalizing integral
$\mathcal I_{l\theta}(A^*A/4)$. On rank $m$ projections in
$\mathbb F^l$ the normalizing integral of $\mathrm{etr}(BP)$ for
Hermitian $B$ of size $l$ is the size $l$ function
$\,{}_0F_0(;;B,P_0)$, $P_0=\mathrm{diag}(I_m,0_{l-m})$.
The two formulas integrate respectively over frames and over their
column spaces.

**Lean shape.**

```lean
theorem projection_normalizer {l : ℕ} (hl : m ≤ l) (B : Herm 𝔽 l) :
    Eval (projectionLaw hl) (fun P => Complex.exp (pair B P)) (pfqTwo [] [] B
      (standardProjection hl)) := by sorry
```

**Present.** The one-column spherical exponential evaluation of 11.5 covers the corresponding real
frame normalizer. TauCeti supplies quotient spaces. The general frame normalizer and
two-spectrum projection formula remain.

**Route.** Push Haar measure through the projection orbit. Use symmetry to place the positive
projection first in 7.3 and specialize 6.4. For the frame integral apply the real
exponential part of 11.5.

**Size.** S.

## 15. Evaluation and asymptotic formulas

[Synopsis](SYNOPSIS.md#15-evaluation-and-asymptotic-formulas) · [Coverage](STRUCTURE.md#15-evaluation-and-asymptotic-formulas)

**Definitions needed.**

Use `boxRatio` for the single update factor and `interlaces` for the finite set of shapes in
15.2, with `size` their weight. `jackEval` evaluates the monic polynomial and `branchCoeff`
is the coefficient of a lower-rank Jack polynomial after grouping by the final variable.
`tailM` is the real difference between the function and its weight truncation. `psiPartial`
is the finite sum inside the brackets in 15.5, without the remainder. The approximation in
15.6 uses the positive root in the unit interval even when the quadratic coefficient
vanishes.

### 15.1. Truncation by weight.

**Statement.** Keeping $|\kappa|\le N$ in 7.2
gives the formal truncation through total degree $N$. When the series
converges in a neighborhood of zero this is the Taylor polynomial of
its sum. The number of partitions of weight $k$ used is the coefficient
of $z^k$ in
$\prod_{i=1}^m(1-z^i)^{-1}$. On adjoining a box to row $i$ the
update of $w_\kappa$ multiplies it by
$$
\frac{\prod_{u=1}^p(a_u+\kappa_i-(i-1)\theta)}
     {\prod_{v=1}^q(b_v+\kappa_i-(i-1)\theta)}.
$$
This update needs no division by a possibly zero upper factorial.

**Lean shape.**

```lean
theorem weight_addBox (hb : Regular θ B) (κ : Shape m k) (i : Fin m) (hi : Addable κ i) :
    weight θ A B (addBox κ i hi) = weight θ A B κ * boxRatio θ A B κ i := by sorry
```

**Present.** Mathlib `regularizedHGFunCoeff_add_one` updates the scalar coefficient including its
factorial. TauCeti `ordinaryHypergeometricCoefficient_add_one` handles the scalar Gauss
recurrence. DLMF `hasFPowerSeriesOnBall_generalizedHypergeometric` gives the scalar
expansion for $p\le q+1$. Its `matrixHypergeometricPFQ_eq_sum_of_neg_nat` identifies an
exact finite weight truncation in the terminating case. `Nat.Partition.hasProd_genFun`
is general generating-function infrastructure. The bounded-length count, general box
update and analytic Taylor statement remain.

**Route.** Use 5.7 in both lists and nonvanishing from 7.1. Count bounded-length shapes by
conjugating diagrams and recording multiplicities of parts up to $m$. Use local
convergence in 7.4 only for the Taylor interpretation.

**Size.** M.

### 15.2. Branching.

**Statement.** In expanding
$P_\kappa^{(\alpha)}(x_1,\ldots,x_j)$ in Jack polynomials of
$x_1,\ldots,x_{j-1}$, the terms are
$P_\mu^{(\alpha)}(x_1,\ldots,x_{j-1})x_j^{|\kappa|-|\mu|}$
times constants depending only on $\kappa,\mu,\alpha$.
The indices interlace,
$\kappa_i\ge\mu_i\ge\kappa_{i+1}$ for $1\le i<j$.
Reusing these values for successive $j$ gives arithmetic cost linear
in $m$ for fixed truncation and fixed parameter counts, given the
eigenvalues. At $tI$ the hook evaluation in 5.8 avoids branching.

**Lean shape.**

```lean
theorem jack_branch (ha : 0 < α) (κ : Shape (m + 1) k) (x : Fin m → ℝ) (t : ℝ) :
    jackEval α κ (Fin.snoc x t) = ∑ μ ∈ interlaces κ, branchCoeff α κ μ * jackEval α μ x * t ^
      (k - size μ) := by sorry
```

**Present.** TauCeti `Schur.Branching` proves `diagramSchurPoly_eq_sum_interlacingShapes` for the
Schur specialization. The Jack coefficients for arbitrary parameter, reuse algorithm and
complexity estimate are missing.

**Route.** Use the one-variable skew Jack expansion. Prove its horizontal-strip support and product
formula for the coefficients independently of the evaluation at ones in 5.8. Store values
by shape and prefix length. At fixed cutoff, bound the number of shape pairs per prefix
independently of $m$.

**Size.** L.

### 15.3. A truncation bound.

**Statement.** For $X\ge0$ and real $c-a,a>r$,
let $M_N$ be the weight $N$ truncation of $M(a;c;X)$. Then
$$
0\le M(a;c;X)-M_N(a;c;X)
  \le e^{\mathrm{tr}\,X}\frac{(\mathrm{tr}\,X)^{N+1}}{(N+1)!}.
$$
Here the beta average in 10.1 samples scalar exponential arguments
in $[0,\mathrm{tr}\,X]$.

**Lean shape.**

```lean
theorem kummer_tail (ha : r < a₀) (hb : r < b₀ - a₀) (hx : PSD X) (N : ℕ) :
    0 ≤ tailM a₀ b₀ X N ∧ tailM a₀ b₀ X N ≤ Real.exp (tr X) * tr X ^ (N + 1) / (N + 1).factorial
      := by sorry
```

**Present.** Scalar exponential remainder estimates are ingredients. No integrated bound for the
weight truncation was located. The real matrix Euler representation used here is itself
admitted.

**Route.** Use 6.6 on each retained degree of the exponential. Subtract the finite integral from 10.1
and apply the scalar Taylor remainder on $[0,\mathrm{tr}\,X]$. Integration against the
probability measure preserves both inequalities.

**Size.** S.

### 15.4. Large positive argument.

**Statement.** For fixed $X>0$ and real
$a,c-a>r$, as $t\to+\infty$,
$$
\begin{aligned}
M(a;c;-tX)&\sim\frac{\Gamma_m(c)}{\Gamma_m(c-a)}\Delta(tX)^{-a},\\
M(a;c;tX)&\sim\frac{\Gamma_m(c)}{\Gamma_m(a)}
       \mathrm{etr}(tX)\Delta(tX)^{a-c}.
\end{aligned}
$$
The two limits describe concentration at opposite endpoints of the
matrix interval in 10.1. Neither formula addresses a singular $X$.

**Lean shape.**

```lean
theorem kummer_large_neg (ha : r < a₀) (hb : r < b₀ - a₀) (hx : PD X) :
    Tendsto (fun u : ℝ => δ (u • X) ^ (a₀ : ℂ) * kummer a₀ b₀ (-(u • X))) atTop (𝓝 (gamma b₀ /
      gamma (b₀ - a₀))) := by sorry
```

**Present.** DLMF `Confluent.AsymptoticConsequences` gives
`tendsto_regularizedHGFun_mul_exp_neg_atTop` for the positive scalar ray, with
$1/\Gamma(c)$ regularization. The negative ray is related by scalar Kummer
transformation. Both matrix asymptotics remain.

**Route.** Split the beta interval at $U<I/2$. Off that interval the trace has a uniform positive
lower bound and the remaining beta weight is integrable. Inside it rescale $U$ by $1/t$
and dominate by a gamma integrand. Apply 10.1 to obtain the positive ray.

**Size.** L.

### 15.5. Second-kind expansion.

**Statement.** For fixed $X>0$, real $a>r$,
fixed real $c$, and $N\ge0$ integral,
$$
\Psi(a;c;tX)=\Delta(tX)^{-a}
\left[\sum_{k=0}^N\frac{(-1)^k}{t^k k!}
  \sum_{|\kappa|=k}(a)_\kappa(a+h-c)_\kappa C_\kappa(X^{-1})
  +O(t^{-N-1})\right]
$$
as $t\to+\infty$. The coefficients form a formal $\,{}_2F_0$ series.
In general this is an asymptotic expansion with no positive radius
of convergence in $1/t$.

**Lean shape.**

```lean
theorem psi_remainder (ha : r < a₀) (hx : PD X) (N : ℕ) :
    (fun u : ℝ => δ (u • X) ^ (a₀ : ℂ) * psi a₀ c₀ (u • X) - psiPartial a₀ c₀ X N u) =O[atTop]
      (fun u : ℝ => u⁻¹ ^ (N + 1)) := by sorry
```

**Present.** DLMF `Confluent.Asymptotics.LargeArgumentU` gives
`hasAsymptoticExpansion_kummerU_of_re_pos` for scalar Tricomi $U$. The partition
coefficients and remainder along a positive definite matrix ray remain.

**Route.** Scale the integration variable in 10.3. Taylor expand the determinant factor in $1/t$ and
control its derivatives on $[0,1]$ by polynomial growth in the trace. Integrate with the
exponential weight and identify coefficients by 6.4 and 6.5. No convergent infinite
expansion is needed.

**Size.** L.

### 15.6. Calibrated Laplace approximation.

**Statement.** For real symmetric $X$
and real $a,c-a>r$, let $u_i$ be the unique root in $(0,1)$ of
$x_i u_i^2+(c-x_i)u_i-a=0$. Define
$$
L(X)=\frac{\prod_i e^{x_i u_i}u_i^a(1-u_i)^{c-a}}
 {\sqrt{\prod_{i\le j}
     [a(1-u_i)(1-u_j)+(c-a)u_i u_j]}}.
$$
The Butler–Wood approximation to $M(a;c;X)$ is $L(X)/L(0)$,
with $u_i=a/c$ at zero. Calibration makes the value at zero exact.
This finite-parameter approximation carries no uniform error assertion.

**Lean shape.**

```lean
theorem saddleRoot_unique (ha : r < a₀) (hb : r < b₀ - a₀) (x : ℝ) :
    ∃! u : ℝ, u ∈ Set.Ioo 0 1 ∧ x * u ^ 2 + (b₀ - x) * u - a₀ = 0 := by sorry
```

**Present.** No calibrated matrix approximation, stationary-root construction or determinant
correction was found. The exact scalar and matrix confluent functions do not supply this
approximation.

**Route.** Divide by $u(1-u)$ and use strict monotonicity of the resulting equation. Include the
linear case $x=0$. Compute the diagonal and off-diagonal Hessian factors and prove
positivity. Show permutation invariance and exact calibration at zero. No accuracy theorem
is implicit.

**Size.** M.

## Build plan

1. **Coordinates and integration.** Use TauCeti's real symmetric measure and
   Cholesky equivalence to fix the real model of 1.1–2.2. The complex model
   has coordinate measure available. Develop the quaternionic determinant and
   trace separately. The gamma integral uses triangular coordinates and can
   precede spectral integration. Prove 3.1–3.4 and 4.3 before the distributional
   shifts in 3.5–3.7. The Laplace theorems in 4.1–4.4 also admit a direct
   Fourier approach.
2. **Polynomial identities.** Start 5.7 on diagrams or padded partitions.
   For 5.1 and 6.2 the triangular and compact group actions suffice.
   Section 5.6 gives an independent triangular
   construction of the Jack basis. Separate its normalization from the
   trace theorem in 5.5. Prove branching in 15.2 before using it for evaluation
   at ones. The integrals in 6.5 and 6.6 can be proved for individual
   polynomials before the trace theorem.
3. **Series and specializations.** Prove 7.1, the coefficient identities
   and finite versions of 7.3 and 8.1–8.3 first. Establish 7.4 from the
   coefficient and polynomial bounds. Use the resulting domination to pass
   from polynomials to functions. This supplies 9.1, 10.1 and 11.3–11.4.
   Establish the local differential equations before relying on them to
   continue a function outside its integral range.
4. **Two independent continuations of the theory.** The Stiefel formula
   and rectangular Fourier integral in 11.5 and 12.2 use 2.5. The general
   index Hankel theory can begin instead with 11.3 and Laplace uniqueness.
   The Laguerre calculations in 12.3–12.5 use translation and zonal integration.
   The determinant formulas of section 13 use the Schur specialization.
5. **Consequences.** Construct the real gamma-law comparison in 14.1 early.
   The eigenvalue densities require 2.3 and 7.3, whereas the largest-root
   formula only needs the interval substitution and 10.1. The asymptotic
   expansions in 15.4–15.5 can proceed from the integrals independently
   of the numerical branching algorithm.

### Suggested first declarations

* **5.7 and 7.1.** The box update and cancellation tests need only finite
  products and scalar Pochhammer factors. Test the first box, the first
  forbidden lower shift and a zero numerator separately.
* **13.4.** The determinant integral is independent of every matrix special
  function definition. At size two, both permutations contribute the same
  signed moment determinant, fixing the factor $2!$.
* **4.6.** On the real cone the two integral evaluations in 3.2 and 3.3
  identify the exact inputs needed to prove both Kober multipliers.
  At size one the left multiplier uses $u+s+1$, the right one $u-s$.
* **15.6.** The scalar root theorem can be proved without defining a
  hypergeometric function. At $x=0$ the equation has the solution $a/c$.
  It is also the root required by calibration.

For normalization tests use $m=1$ for scalar reductions, $m=2$ for the
two degree-two shapes and a rank-one argument in a larger space for 7.5.
For the two-argument series test $Y=I$ and $Y=0$ separately. For probability
laws evaluate Laplace transforms at zero and check the first derivative
against the mean. These tests distinguish the factors from coordinate measure,
Haar probability, Riesz normalization and the conventional Wishart scale.
