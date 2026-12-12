# Special functions of matrix argument in Mathlib, TauCeti and DLMF

The [synopsis](SYNOPSIS.md) has 91 entries in 15 sections. Across the three libraries
the inventory finds **1 covered, 73 partly covered and 17 not covered**. Of the partial matches,
30 are confined to size one. The [bibliography](SFMAT-bib.md) gives the mathematical sources.

The strongest matrix results concern integration on real symmetric matrices, zonal
integrals, convergence and confluence of one-argument series, and central Wishart laws.
The general trace decomposition is an important exception. The proof of the real matrix
exponential expansion depends on that admitted identity.

## Reading the inventory

* **Covered** means that the entire entry is available, allowing equivalent mathematical
  representations. Definitions suffice when the entry itself only specifies terminology.
* **Partly covered** means that at least one assertion or substantive special case holds.
  **Size one only** marks a partial match confined to scalar arguments. This includes
  ordinary scalar identities in equivalent normalizations. It gives no reduction theorem
  from matrices to scalars. A result for one column and arbitrarily many rows has $m=1$.
* **Not covered** means that only ingredients, related results or admissions were found.
  An admitted declaration and any consequence depending on it receive no proof credit.
  A definition by a totalized integral or series alone gives no convergence assertion.

The labels name the libraries supplying the counted matches. For 5.3 TauCeti covers
all the partition conventions, while Mathlib and DLMF each supply part. Libraries also supply
ingredients described in the text. The counts for individual libraries overlap.

* **Mathlib** has 0 covered, 15 partly covered and 76 not covered.
* **TauCeti** has 1 covered, 30 partly covered and 60 not covered.
* **DLMF** has 0 covered, 59 partly covered and 32 not covered.

## Sources and conventions

The source baseline uses Lean `v4.36.0` and the pins in [lake-manifest.json](lake-manifest.json).

* [Mathlib](https://github.com/leanprover-community/mathlib4/tree/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib)
  `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`, tag `v4.36.0`.
* [TauCeti](https://github.com/TauCetiProject/TauCeti/tree/d91980bdc255e6e50506be147ad9bcb88eb9fcc0/TauCeti)
  `d91980bdc255e6e50506be147ad9bcb88eb9fcc0`, tag `v4.36.0`.
* The sibling source tree `../lean-DLMF/DLMF/` at
  `6f0bc49410a9759d879c784235b5f5af2c80f52a`. DLMF here means that Lean library.
  Its results are inventoried separately from the dependencies of SFMAT.

Module paths omit the library prefix. TauCeti matrix measures are under
`MeasureTheory.Measure.SymmetricMatrix` and `MeasureTheory.Measure.HermitianMatrix`.
Its multivariate gamma files are in `Analysis.SpecialFunctions.MultivariateGamma`,
its probability families in `Probability.Distributions` and its Schur polynomials in
`RingTheory.MvPolynomial.Symmetric.Schur`. A declaration name without a namespace
is given relative to the indicated source area.

DLMF matrix results are under `DLMF.MatrixArgument`. The entry points are `Basic`,
`GammaBeta`, `MatrixIntegrals`, `Zonal`, `Generalized`, `GeneralizedConfluence`,
`Bessel`, `Confluent` and `Gaussian`. Here $d=1$, $h=(m+1)/2$ and $r=(m-1)/2$.
Complex parameters and a complex symmetric Laplace variable still refer to the real
symmetric integration cone. `HasIntegralOn` includes integrability and the value.
`zonalPolynomial` includes an explicit factor `zonalPolynomialAtOne` multiplying the
orthogonal average. The inventory uses this conventional real zonal normalization
for individual polynomial results and records the trace sum separately.

Scalar DLMF declarations are in `DLMF.Hypergeometric` (source directories
`Hypergeometric` and `GeneralizedHypergeometric`), `DLMF.Confluent`, `DLMF.Bessel`,
`DLMF.Gamma`, `DLMF.SphericalHarmonics` and `DLMF.OrthogonalPolynomials`.
Scalar regularization divides by the product of the lower gamma factors at admissible
parameters. In the Wishart sources the degree parameter is $2a$ and the scale is $C/2$.

## Index

* [1. Positive matrices and homogeneous spaces](#1-positive-matrices-and-homogeneous-spaces) (6)
* [2. Integration on matrix spaces](#2-integration-on-matrix-spaces) (5)
* [3. Gamma, beta and Riesz integrals](#3-gamma-beta-and-riesz-integrals) (7)
* [4. Laplace transforms and fractional integration](#4-laplace-transforms-and-fractional-integration) (6)
* [5. Spherical functions and zonal polynomials](#5-spherical-functions-and-zonal-polynomials) (8)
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
* [Admission dependencies](#admission-dependencies)
* [Principal gaps](#principal-gaps)

## 1. Positive matrices and homogeneous spaces

* **1.1. Matrix cones.** *Partly covered (TauCeti).*
  TauCeti's `finrank_symmetricMatrix` and `finrank_hermitianMatrix` give $m(m+1)/2$ and $m^2$
  in the two `Basic` files for symmetric and Hermitian measures. Mathlib supplies
  `Matrix.PosDef` and `Matrix.PosSemidef`. DLMF uses `SymMatrix`, `posDefCone` and
  `matrixInterval`. The quaternionic dimension and the uniform formulation remain.

* **1.2. Spectral calculus.** *Partly covered (Mathlib, TauCeti).*
  Mathlib `Analysis.Matrix.Spectrum` proves `Matrix.IsHermitian.spectral_theorem`,
  `det_eq_prod_eigenvalues` and `trace_eq_sum_eigenvalues` over real and complex scalars.
  TauCeti's `inner_eq_trace_mul` and `inner_eq_re_trace_mul` give the trace pairings.
  `closure_posDefMatrix` identifies the real closure. This leaves the Moore determinant,
  quaternionic spectral theorem and full cone duality.

* **1.3. Congruence and the symmetric space.** *Partly covered (Mathlib, TauCeti).*
  TauCeti `LinearAlgebra.Matrix.Cholesky.Basic` gives the real orbit factorization
  `cholesky_mul_transpose`, and `posDef_symmetricCongruence_iff` describes the action.
  Mathlib's `mem_unitaryGroup_iff` supplies the stabilizer condition. The symmetric-space
  identification with its metric, symmetries and geodesics remains.

* **1.4. Jordan formulation.** *Partly covered (TauCeti).*
  For real invertible symmetric factors, `det_symmetricCongruence_apply` gives the quadratic
  determinant law in congruence form. Mathlib's `CFC.sqrt_mul_sqrt_self` supplies positive
  square roots. The Euclidean Jordan structure, Peirce spaces and symmetric-cone
  correspondence are missing.

* **1.5. Product arguments.** *Partly covered (Mathlib).*
  Mathlib `Matrix.charpoly_mul_comm` gives the spectral interchange by taking the factors
  $X^{1/2}Y^{1/2}$ and $Y^{1/2}X^{1/2}$. `Matrix.det_one_sub_mul_comm` gives the determinant
  interchange. This covers the commutative scalar cases, without the quaternionic
  interpretation or a general extension theorem for the matrix functions.

* **1.6. Generalized powers.** *Partly covered (TauCeti, DLMF).*
  TauCeti `LinearAlgebra.Matrix.Cholesky.Equiv` gives `eq_cholesky_of_mul_transpose_self_eq`
  and `choleskyEquiv`. DLMF `GammaBeta.CholeskyCoordinates` computes
  `leadingMinor_lowerTriangleMatrix_mul_transpose`. In `GammaBeta.GammaIntegrals`,
  `leadingMinorPowProd_lower_conj` proves multiplicativity for natural indices, in particular
  partitions. General complex powers under triangular congruence remain.

**Section totals** — 0 covered, 6 partly covered and 0 not covered.

## 2. Integration on matrix spaces

* **2.1. Measures and Jacobians.** *Partly covered (TauCeti, DLMF).*
  TauCeti's `symmetricLebesgue` and `hermitianLebesgue` have the volume comparisons
  `volume_symmetricMatrix_eq_smul_symmetricLebesgue` and
  `volume_hermitianMatrix_eq_smul_hermitianLebesgue`. For real matrices see
  `det_symmetricCongruenceLinearMap`, `map_symmetricCongruence_symmetricLebesgue`,
  `abs_det_fderiv_symmetricInv` and `map_symmetricInv_symmetricLebesgue`. DLMF
  `setIntegral_posDefCone_inv` in `MatrixIntegrals` gives substitution for measurable complex
  integrands. General-field Jacobians and the paired invariances of $d_*X$ remain.

* **2.2. Triangular coordinates.** *Partly covered (TauCeti, DLMF).*
  TauCeti `LinearAlgebra.Matrix.Cholesky.Jacobian` proves
  `abs_det_fderiv_choleskyReconstructionCoordinates`. The measure version
  `integral_posDef_symmetricLebesgue` in `SymmetricMatrix.Cholesky` uses the positive diagonal
  region. DLMF `GammaBeta.CholeskyCoordinates` proves the separated real integral in
  `hasIntegralOn_multivariateGammaVecIntegrand`. The exponents for $d=2,4$ remain.

* **2.3. Spectral integration.** *Not covered.*
  TauCeti's `measurePreserving_hermitianConj_hermitianLebesgue` and orthogonal conjugation
  invariance, DLMF's `orthogonalHaar` and the Selberg weights support the formula. None gives
  disintegration into eigenvalues and orbital probability with $c_m$.

* **2.4. Logarithmic coordinates.** *Not covered.*
  Scalar exponential substitution and the Vandermonde product are available. The invariant
  radial measure in logarithmic coordinates and its restriction to the determinant-one
  geometry are missing.

* **2.5. Stiefel and Grassmann spaces.** *Partly covered (TauCeti).*
  TauCeti `Topology.Grassmannian.FrameQuotient` gives `unitaryQuotientHomeomorph` and
  `unitaryStabilizerHomeomorph` for real and complex frames.
  `Geometry.Manifold.Instances.Stiefel.Homogeneous` relates the frame models. Mathlib has
  `Grassmannian`. The rectangular polar integration formula with its gamma constant remains.

**Section totals** — 0 covered, 3 partly covered and 2 not covered.

## 3. Gamma, beta and Riesz integrals

* **3.1. Gamma function of the cone.** *Partly covered (Mathlib, TauCeti, DLMF).*
  Mathlib `Complex.Gamma_eq_integral` and `Complex.Gamma_add_one` cover size one. TauCeti
  `integral_posDef_multivariateGamma` proves the real scalar-parameter formula. DLMF
  `multivariateGamma_eq_integral` and `multivariateGammaVec_eq_integral` prove the real cone
  identities for complex parameters, with $(j-1)/2$ written using zero-based indices.
  `multivariateGamma_ofReal` identifies the two conventions. Necessity for the vector
  integral, full continuation and the other fields remain. TauCeti's `Divergence` treats
  failure of positivity of the rate matrix.

* **3.2. Beta integral of the first kind.** *Partly covered (Mathlib, DLMF).*
  Mathlib `Complex.Gamma_mul_Gamma_eq_betaIntegral` and `betaIntegral_scaled` cover the scalar
  beta integral and scaling. DLMF `GammaBeta.BetaIntegrals` gives
  `multivariateBeta_eq_integral` for the real interval $(0,I)$ with both real parts above $r$.
  General upper endpoint and other fields remain.

* **3.3. Beta integral of the second kind.** *Partly covered (TauCeti, DLMF).*
  TauCeti `Analysis.SpecialFunctions.Beta.Basic` proves `integral_rpow_mul_one_add_rpow` for
  positive real parameters in size one. DLMF `multivariateBeta_eq_integral_posDefCone` proves
  the real matrix evaluation for complex parameters. The full substitution with its Jacobian
  across fields remains.

* **3.4. Dirichlet integral.** *Partly covered (TauCeti, DLMF).*
  TauCeti `Dirichlet.Density` gives `lintegral_dirichletChartPDF_eq_one` for real scalar
  shapes. DLMF `Gamma.Multidimensional.LaguerreSelbergLimit` gives `dirichlet_simplex_full`
  with complex exponents of positive real part for size one. For two factors the real matrix
  case is `multivariateBeta_eq_integral` in 3.2. No arbitrary matrix simplex evaluation was
  found.

* **3.5. Determinant differential operator.** *Partly covered, size one only (Mathlib).*
  Mathlib `Complex.hasStrictDerivAt_cpow_const` gives the size-one power derivative on the
  positive ray. Matrix determinant differentiation and the trace pairing are ingredients. The
  order-$m$ Cayley identity is missing.

* **3.6. Riesz distributions.** *Not covered.*
  DLMF's gamma integral and the Laplace transform of determinant powers treat the integrable
  range. Neither this calculation nor Mathlib's distribution theory gives the entire Riesz
  family, its convolution law or its differential shift.

* **3.7. Positivity and rank.** *Partly covered (TauCeti, DLMF).*
  TauCeti `Probability.Distributions.Wishart.Rank` and `GramSupport` give
  `ae_rank_eq_wishartGramMeasure` and `support_wishartGramMeasure_of_posDef` for the real
  Gaussian Gram model. They give the rank and support of the corresponding tilted laws.
  TauCeti and DLMF give the normalizing integral in the continuous real-cone range in 3.1.
  Identification with continued Riesz distributions and the necessity of the positivity set
  are missing.

**Section totals** — 0 covered, 6 partly covered and 1 not covered.

## 4. Laplace transforms and fractional integration

* **4.1. Tube domain.** *Partly covered (DLMF).*
  DLMF `GammaBeta.LaplaceTransform` proves `matrixLaplaceTransform_integrableOn_analyticOnNhd`
  on $\Re Z>X_0>0$ for measurable data with a strict exponential envelope
  $\|f(X)\|<\mathrm{etr}(-X_0X)$. Analyticity under the synopsis's absolute convergence
  assumption, uniqueness and the holomorphic determinant logarithm on the full tube remain.

* **4.2. Inversion.** *Partly covered (DLMF).*
  `matrixLaplaceTransform_inversion` uses the same envelope, continuity on the positive cone
  and integrability on the vertical slice. The real symmetric coefficient includes
  $2^{m(m-1)/2}$. Mathlib `MeasureTheory.Integrable.fourierInv_fourier_eq` supplies the
  general inversion theorem. The weaker pointwise assumptions and other fields are
  outstanding.

* **4.3. Powers under the transform.** *Partly covered (TauCeti, DLMF).*
  TauCeti `integral_det_rpow_mul_exp_neg_trace_inv_mul` handles real powers with positive rate
  in conjunction with `integrableOn_posDef_det_rpow_mul_exp_neg_trace_mul`. In size one
  `integral_cpow_mul_exp_neg_mul_Ioi_of_re_pos` allows complex rate. DLMF
  `hasIntegralOn_laplace_det_cpow` allows complex powers.
  `hasIntegralOn_laplace_leadingMinorPowProd` handles $s=a+\kappa$ for partitions and
  $\Re a>r$, with the power at $S^{-1}$. Arbitrary vector weights, the complex tube and
  continuation remain.

* **4.4. Cone convolution.** *Partly covered (DLMF).*
  DLMF `matrixLaplaceTransform_matrixConvolution` proves multiplicativity for measurable
  functions with the common envelope of 4.1. Mathlib `Analysis.Fourier.Convolution` treats
  ordinary convolution. The general absolutely damped cone version and the almost-everywhere
  existence assertion remain.

* **4.5. Riemann–Liouville integral.** *Not covered.*
  `matrixConvolution` and the determinant transform are ingredients for fractional
  integration. No theorem identifies the stated integral with a continued convolution operator
  and proves its laws.

* **4.6. Kober integrals.** *Not covered.*
  Scalar beta evaluation and DLMF's two matrix beta integrals provide the constants. The Kober
  operators and both actions on determinant powers are missing.

**Section totals** — 0 covered, 4 partly covered and 2 not covered.

## 5. Spherical functions and zonal polynomials

* **5.1. Spherical mean.** *Not covered.*
  DLMF `zonalPolynomial_conj` gives invariance for a scaled partition average. There is no
  general $\phi_s$ with its product formula, shifted symmetry or invariant differential
  equations.

* **5.2. Spherical transform.** *Partly covered (DLMF).*
  On the scalar line the kernel is a determinant power and DLMF
  `multivariateGamma_eq_integral` gives the real gamma transform value. The vector integral in
  3.1 lacks the spherical average. No general spherical transform or multiplicative
  convolution theorem was found.

* **5.3. Partitions.** *Covered (TauCeti).*
  Mathlib `Nat.Partition` and `YoungDiagram` supply parts and diagrams. TauCeti
  `Combinatorics.Enumerative.Partition.Dominance` gives `Nat.Partition.Dominates` and
  `dominates_iff_forall_fin`. `Combinatorics.Young.Diagram` gives `le_iff_forall_rowLen_le`
  and `card_eq_sum_range_rowLen`. A diagram of size $k$ with at most $m$ rows has exactly the
  required padded row lengths. DLMF `partitions` and `mem_partitions` use antitone vectors of
  sum $k$ directly.

* **5.4. Spherical polynomials.** *Partly covered (DLMF).*
  DLMF `Zonal` proves `zonalPolynomial_exists_symmetric`,
  `zonalPolynomial_eq_diagonal_eigenvalues` and `zonalPolynomial_smul` for the scaled real
  polynomial. The polynomial is in eigenvalues. The full invariant basis in matrix entries and
  the fixed-line assertion remain.

* **5.5. Zonal normalization.** *Partly covered (DLMF).*
  `zonalPolynomial_nonneg` is proved for positive definite real arguments.
  `zonalPolynomial_zero` evaluates at the zero matrix, and `zonalPolynomial_fin_one` gives the
  monomial in size one. The trace normalization `sum_zonalPolynomial` is admitted. Positivity
  of every normalization, the singular rank criterion and the full trace decomposition remain.

* **5.6. Jack parameter and eigenoperator.** *Partly covered (TauCeti).*
  TauCeti `RingTheory.MvPolynomial.Symmetric.Schur.Monomial` gives
  `schurPoly_eq_sum_kostkaNumber_smul_msymm` for the Schur specialization, with
  `kostkaNumber_self` and `dominates_of_kostkaNumber_ne_zero` in `Combinatorics.Young.Kostka`
  giving triangularity. The identification with Jack polynomials, arbitrary parameter and
  eigenoperator remain.

* **5.7. Generalized factorials.** *Partly covered (Mathlib, DLMF).*
  Mathlib `ascPochhammer_succ_eval` handles the scalar step. DLMF
  `partitionalShiftedFactorial` uses the real-cone shifts and `multivariateGammaVec_add_div`
  proves the gamma quotient when the denominator gamma is nonzero. The uniform shift and box
  rule for all parameters remain.

* **5.8. Hook products.** *Partly covered (DLMF).*
  TauCeti `Combinatorics.Young.HookLength.Basic` supplies `armLength`, `legLength` and
  `hookLength`, with `standardCount_eq_factorial_div_prod_hookLength` for ordinary hooks. DLMF
  `zonalPolynomialAtOne_single` evaluates the identity constant for real one-row shapes.
  General Jack hook products and their normalization identities remain.

**Section totals** — 1 covered, 6 partly covered and 1 not covered.

## 6. Polynomial identities and integral formulas

* **6.1. Degree two.** *Partly covered, size one only (DLMF).*
  DLMF `zonalPolynomial_fin_one` gives $C_{(2)}(x)=x^2$. No two-shape degree-two decomposition
  for $m\ge2$ was located.

* **6.2. Averaging a product.** *Not covered.*
  DLMF's orthogonal invariance and Haar integral definition concern a single argument. They do
  not prove factorization of the mean of a product, even at the level of a general trace
  integral.

* **6.3. Generalized binomial coefficients.** *Partly covered, size one only (Mathlib).*
  Mathlib `add_pow` is the scalar translation formula. DLMF's `zonalPolynomial_fin_one`
  identifies the scalar monomial. The coefficients of the multivariate translation,
  containment and weight sums are missing.

* **6.4. Exponential and binomial expansions.** *Partly covered, size one only (Mathlib,
  DLMF).*
  Mathlib `Complex.regularizedHGFun_zero_zero` and DLMF
  `Hypergeometric.regularizedHGFun_singleton_zero` give the scalar exponential and binomial
  functions. The matrix exponential theorem `matrixHypergeometric0F0_eq_expTrace` uses the
  admitted trace sum. `matrixHypergeometric1F0_eq_det_cpow` is itself admitted, even with
  $0<T<I$.

* **6.5. Laplace integral of a zonal polynomial.** *Partly covered (DLMF).*
  `hasIntegralOn_zonalPolynomial_laplace` in `Zonal` proves the real case $Y=I$ with
  $\Re a>r$, with gamma factor written as $\Gamma_m(a+\kappa)$. The free factor $Y$ and other
  fields remain.

* **6.6. Beta integral of a zonal polynomial.** *Partly covered (TauCeti, DLMF).*
  TauCeti `integral_pow_betaMeasure_eq_prod` gives the scalar beta moment. DLMF
  `hasIntegralOn_zonalPolynomial_beta` handles the positive definite real $Y$ case with the
  sandwich $U^{1/2}YU^{1/2}$ and unnormalized density. Extension to arbitrary Hermitian $Y$
  and other fields remains.

**Section totals** — 0 covered, 5 partly covered and 1 not covered.

## 7. Hypergeometric series

* **7.1. Parameters.** *Partly covered (DLMF).*
  In `Generalized`, `partitionalShiftedFactorial_ne_zero` converts nonvanishing of the
  real-cone gamma product to nonvanishing for every partition.
  `matrixHypergeometric2F1_self_right` cancels a common parameter for this pair of lists.
  General list cancellation and general shifts remain.

* **7.2. One argument.** *Partly covered (Mathlib, TauCeti, DLMF).*
  Mathlib `ordinaryHypergeometric_zero` gives the scalar Gauss value. TauCeti
  `deriv_ordinaryHypergeometric_zero` gives its linear coefficient. DLMF
  `matrixHypergeometricPFQ` defines the one-argument series, `matrixHypergeometricPFQ_zero`
  gives one at zero and `matrixHypergeometricPFQ_conj` gives orthogonal invariance. The
  general linear term and the two matrix identifications in 6.4 remain.

* **7.3. Two arguments.** *Not covered.*
  No two-spectrum series or orbit-averaging theorem was found. The product inside DLMF's
  integrals represents one spectrum. A scalar series in two variables, such as an Appell
  function, also has a different indexing rule.

* **7.4. Convergence.** *Partly covered (Mathlib, TauCeti, DLMF).*
  Mathlib's `radius_regularizedHGFunSeries_eq_top` and `radius_regularizedHGFunSeries_eq_one`
  and TauCeti's `summable_norm_regularizedHGFun` treat scalar series. DLMF
  `matrixHypergeometricPFQ_summable_of_le` and `matrixHypergeometricPFQ_summable_of_eq_succ`
  give absolute summability and the sum for real symmetric matrices.
  `not_summable_matrixHypergeometricPFQ_of_eq_succ` and
  `not_summable_matrixHypergeometricPFQ_of_lt` exclude absolute summability outside the
  indicated ranges with no nonpositive integral upper parameter. These conclusions leave the
  explicit growth assertion, local uniformity, two spectra and other fields.

* **7.5. Termination and rank reduction.** *Partly covered (Mathlib, TauCeti, DLMF).*
  Mathlib `ordinaryHypergeometricSeries_eq_zero_of_neg_nat` and TauCeti
  `ordinaryHypergeometric_neg_nat_eq_sum` treat scalar termination. DLMF
  `matrixHypergeometricPFQ_eq_sum_of_neg_nat` gives the real bound $mN$, and
  `matrixHypergeometricPFQ_fin_one` gives the scalar series in size one. This does not reduce
  a rank-one input of arbitrary size. General rank stability and truncation by length remain.

* **7.6. Scalar multiples of the identity.** *Partly covered, size one only (DLMF).*
  `regularizedHGFun_singleton_zero` gives the binomial evaluation in size one. The real
  one-row constant `zonalPolynomialAtOne_single` supplies one family of coefficients. The
  general scalar-matrix evaluation requires all shapes and the missing binomial identity.

**Section totals** — 0 covered, 5 partly covered and 1 not covered.

## 8. Integral transforms of the series

* **8.1. Laplace recurrence.** *Partly covered, size one only (DLMF).*
  DLMF `GeneralizedHypergeometric.Integrals` gives
  `generalizedHypergeometric_laplace_integral` for scalar arguments. The real matrix
  `hasIntegralOn_matrixHypergeometricPFQ_laplace` in `GeneralizedConfluence` is proved for
  $-X$ inside the function and $-S^{-1}$ on the right, with $S>I$ when $p=q$. This sign
  corresponds to $Y=-I$, outside 8.1. The positive product formula remains.

* **8.2. Beta recurrence.** *Partly covered, size one only (DLMF).*
  `generalizedHypergeometric_euler_integral` proves the scalar recurrence for regular lower
  parameters and the appropriate beta exponents. `hasIntegralOn_matrixHypergeometricPFQ_euler`
  is admitted. The zonal beta integral in 6.6 supplies individual terms.

* **8.3. Two-argument Laplace recurrence.** *Not covered.*
  The missing two-spectrum series and its averaging relation are needed here. The signed
  one-argument Laplace recurrence does not give the second matrix argument.

* **8.4. Confluence.** *Partly covered (DLMF).*
  DLMF `GeneralizedConfluence` proves `tendsto_matrixHypergeometricPFQ_snoc` for $p\le q$ and
  `tendsto_matrixHypergeometricPFQ_snoc_denom` also for $p=q+1$ inside the spectral unit ball.
  These are pointwise limits as a real parameter tends to positive infinity. The scalar
  versions are `generalizedHypergeometric_upper_confluence` and
  `generalizedHypergeometric_lower_confluence`. Local uniformity and other fields remain.

**Section totals** — 0 covered, 3 partly covered and 1 not covered.

## 9. The Gauss function

* **9.1. Euler integral.** *Partly covered, size one only (TauCeti, DLMF).*
  TauCeti `Hypergeometric.EulerIntegral` gives `intervalIntegrable_eulerIntegrand` and
  `analyticOnNhd_eulerIntegral` on the scalar cut plane. DLMF `Hypergeometric.Basic.CutPlane`
  gives `ordinaryHypergeometric_eq_integral`. The matrix
  `hasIntegralOn_matrixHypergeometric2F1` is admitted. Tube continuation remains.

* **9.2. Gauss summation.** *Partly covered, size one only (DLMF).*
  DLMF `Hypergeometric.EulerIntegral` gives `gauss_summation` and `Solutions.Connections`
  gives `tendsto_ordinaryHypergeometric_left_one` in size one. `matrixHypergeometric2F1_one`
  is admitted. Matrix boundary convergence, evaluation and necessity remain.

* **9.3. Pfaff and Euler transformations.** *Partly covered, size one only (DLMF).*
  `Hypergeometric.Transformations` proves `pfaff_transformation` and `euler_transformation` in
  the scalar domains of the series. In `Gaussian` both `matrixHypergeometric2F1_pfaff` and
  `matrixHypergeometric2F1_euler` are admitted. The Pfaff statement assumes $0<T<I/2$. The
  matrix identities on the continued domain remain.

* **9.4. Terminating summation.** *Partly covered, size one only (TauCeti, DLMF).*
  TauCeti `Hypergeometric.ChuVandermonde` proves `ordinaryHypergeometric_neg_nat_one` assuming
  the finite denominator is nonzero. DLMF `chu_vandermonde` proves the scalar identity for
  admissible $c$. The rectangular factorial quotient for arbitrary size remains.

* **9.5. Differential system.** *Partly covered, size one only (TauCeti, DLMF).*
  TauCeti `ordinaryHypergeometric_gaussEquation_of_norm_lt_one` gives the scalar equation.
  DLMF `ordinaryHypergeometric_ode` also treats size one. DLMF defines `gaussPDEOperator`, but
  `matrixHypergeometric2F1_gaussPDE` and `eq_matrixHypergeometric2F1_of_gaussPDE` are
  admitted. No matrix system, collision extension or uniqueness theorem was found.

**Section totals** — 0 covered, 5 partly covered and 0 not covered.

## 10. Confluent functions

* **10.1. First kind.** *Partly covered, size one only (Mathlib, DLMF).*
  Mathlib `analyticOnNhd_regularizedHGFun_of_card_le` covers scalar analyticity under constant
  regularization. DLMF `Confluent` proves `kummerM_eq_euler_integral` and
  `kummerM_kummer_transform` for scalar functions. The matrix
  `hasIntegralOn_matrixHypergeometric1F1` and `matrixHypergeometric1F1_kummer` are admitted.
  Pointwise summability alone does not give the matrix analyticity claim.

* **10.2. Confluent system.** *Partly covered (DLMF).*
  `tendsto_matrixHypergeometricPFQ_snoc` gives the real matrix limit in the entry. DLMF
  `Confluent.Basic.KummerProperties` proves `kummerM_ode` for admissible scalar parameters.
  The multivariate equations and characterization remain.

* **10.3. Second kind.** *Partly covered (DLMF).*
  `matrixKummerPsi` and `integrableOn_matrixKummerPsi` give the integral and its convergence
  for real positive definite arguments with $\Re a>r$. `hasIntegralOn_matrixKummerPsi_mellin`
  is a related transform. DLMF `kummerU_laplace` treats scalar Tricomi $U$. The matrix system
  and value at zero remain.

* **10.4. Second-kind transformation.** *Partly covered, size one only (DLMF).*
  DLMF `Confluent.BasicProperties.Continuity` proves `kummerU_kummer_transform_all` for
  nonzero scalar argument. No corresponding two-parameter matrix transformation was located.
  The determinant power transform in 4.3 supplies the calculation for $c=a+h$.

* **10.5. Laplace pair.** *Partly covered, size one only (DLMF).*
  DLMF `Confluent.Integrals.Laplace` proves `laplace_regularizedHGFun_of_norm_lt` for the
  scalar regularized functions. The common regularizing factor is $1/\Gamma(c)$. The admitted
  `hasIntegralOn_matrixHypergeometric1F1_laplace` sets the weight parameter equal to the lower
  parameter, giving a determinant on the right. Even that statement leaves the independent
  weight $b$ open.

**Section totals** — 0 covered, 5 partly covered and 0 not covered.

## 11. Bessel functions and matrix convolutions

* **11.1. First kind.** *Partly covered (DLMF).*
  DLMF `matrixBesselA_eq_matrixHypergeometric0F1` proves the real normalization with
  $b=\nu+h$. `Bessel.Basic.RegularizedSeries` gives `besselJ_eq_regularized` in one variable.
  The three-field treatment of both kernels remains.

* **11.2. Bessel system.** *Partly covered (DLMF).*
  `tendsto_matrixHypergeometric1F1_matrixBesselA` gives the real confluence limit in the form
  $A_\nu(T)/A_\nu(0)$ and `matrixBesselA_zero` gives the denominator. `regularized0F1_ode` is
  the scalar modified equation. The coupled radial systems are missing.

* **11.3. Laplace characterization.** *Partly covered, size one only (DLMF).*
  `generalizedHypergeometric_laplace_integral` specializes to the scalar Bessel transform at
  unit rate. The matrix `hasIntegralOn_matrixBesselA_laplace` is admitted. The signed
  recurrence of 8.1 would also require the unproved matrix exponential identification to yield
  the exponential kernel.

* **11.4. Sonine integral.** *Partly covered, size one only (DLMF).*
  DLMF `intervalIntegrable_and_integral_regularized0F1_beta` in
  `GeneralizedHypergeometric.Integrals` gives the scalar shift with arbitrary complex
  argument. `besselJ_sonine_angular` gives the angular version. The matrix beta average is
  missing.

* **11.5. Stiefel integral.** *Partly covered, size one only (DLMF).*
  DLMF `SphericalHarmonics.FourierBessel` proves `integral_sphere_exp_mul_harmonic` for
  dimension at least two and complex frequency. Degree zero gives the one-column real Stiefel
  integral after normalization by sphere area. The square orthogonal-group statement
  `integral_expTrace_orthogonal` is admitted. General frame averages and the matrix bound
  remain.

* **11.6. Product formula.** *Not covered.*
  The matrix-ball beta weight and the positive Bessel product have no matching theorem. Scalar
  addition and Sonine formulas lack this probability convolution.

* **11.7. Bessel convolution.** *Not covered.*
  Neither a matrix Bessel hypergroup nor its dual and spectral quotient was found. The
  additive convolution of 4.4 uses a different operation.

* **11.8. Second kind.** *Partly covered (DLMF).*
  `integrableOn_matrixBesselB` and `matrixBesselB_neg` give real convergence and reflection.
  DLMF places the argument on the linear term in the exponential, so
  $B_\nu(X)=\mathcal K_{-\nu}(X)$ by inversion. Its factor $\Delta(X)^{-\nu}$ is consistent
  with the synopsis. `Bessel.KIntegralRep` gives `besselK_eq_integral_schlafli` on a sector
  containing the positive ray. Entire dependence for general cones remains.

* **11.9. Two scales and Mellin integral.** *Partly covered, size one only (DLMF).*
  DLMF `Bessel.KMellin` gives `besselK_mellin` for $|\Re\nu|<\Re\mu$. The scalar Mellin
  formula uses $\mu=2s+\nu$ and the argument $2\sqrt{x}$. The free matrix scales and cone
  Mellin integral remain.

**Section totals** — 0 covered, 7 partly covered and 2 not covered.

## 12. Hankel transforms and Laguerre polynomials

* **12.1. Hankel transform.** *Partly covered, size one only (DLMF).*
  The scalar Gaussian image follows in the equivalent Bessel integral form of
  `generalizedHypergeometric_laplace_integral` at unit rate. Mathlib Fourier inversion and
  Plancherel are ingredients. No cone $L^2$ involution or unitarity theorem was found.

* **12.2. Rectangular Fourier transform.** *Partly covered, size one only (DLMF).*
  `fourierInv_radial_mul_surface_harmonic` in `SphericalHarmonics.FourierBessel` treats the
  real one-column case in dimension at least two, with the opposite sign and $2\pi$ in the
  Fourier convention. The degree-zero angular factor is constant. The rectangular matrix
  kernel and volume factor remain.

* **12.3. Laguerre polynomials.** *Partly covered, size one only (DLMF).*
  DLMF `OrthogonalPolynomials.Classical` gives `laguerreExtended_eq_gamma_mul_regularized`.
  The usual scalar polynomial has index $b-1$ and needs the factor $k!$ here.
  `matrixLaguerreL` uses a single degree parameter. No general partition-indexed polynomial
  was found.

* **12.4. Laplace image.** *Partly covered, size one only (DLMF).*
  DLMF `OrthogonalPolynomials.Integrals.LaguerreFractional` proves
  `laguerrePolynomialL_laplace_transform` with scalar exponent $b-1$ and Laplace variable
  $S-1$. The general spherical factor and matrix mean remain.

* **12.5. Orthogonality.** *Partly covered, size one only (DLMF).*
  `laguerrePolynomialL_orthogonal` gives scalar orthogonality for distinct indices and
  exponent greater than $-1$. The matrix squared norms and invariant completeness remain.

* **12.6. Hankel eigenfunctions.** *Partly covered, size one only (DLMF).*
  `OrthogonalPolynomials.Integrals.LaguerreHankel` proves `integral_laguerreExtended_hankel`
  with the scalar eigenvalue $(-1)^k$ in rescaled variables. The matrix basis and its spectral
  decomposition are missing.

* **12.7. Rectangular partitions.** *Partly covered (TauCeti, DLMF).*
  TauCeti `Schur.FullColumns` proves `diagramSchurPoly_eq_prod_X_pow_mul_of_rowLen_eq_add`,
  the full-column factorization for the complex Schur case. DLMF gives the scalar terminating
  relation in 12.3. Its `matrixLaguerreL` with parameters $b-h,N$ defines the gamma-ratio side
  directly. Equality to the partition construction remains.

**Section totals** — 0 covered, 7 partly covered and 0 not covered.

## 13. Unitary integrals and determinants

* **13.1. Schur polynomials.** *Partly covered (TauCeti).*
  TauCeti `Schur.Bialternant` proves `diagramSchurPoly_mul_alternant` and
  `schurPoly_mul_alternant` as polynomial identities, including collisions.
  `eval_one_schurPoly_eq_card_boundedSSYT` counts tableaux.
  `RepresentationTheory.ClassicalGroups.HookContent` gives
  `weylDimension_weightOfShape_eq_prod_div`. Mathlib `Matrix.det_vandermonde` supplies the
  denominator with columns in increasing degree. The link to the trace-normalized complex
  $C_\kappa$ remains.

* **13.2. Determinant of scalar functions.** *Not covered.*
  The bialternant identity, scalar hypergeometric functions and TauCeti
  `LinearAlgebra.Matrix.ConfluentVandermonde` supply ingredients. No determinant with the
  shifted parameter lists or collision prescription for the matrix series was located.

* **13.3. Harish-Chandra–Itzykson–Zuber integral.** *Not covered.*
  Unitary Haar integration, character theory and the Vandermonde determinant are available. No
  orbital exponential evaluation with its factorial constant and confluent limits was found.

* **13.4. Andréief identity.** *Not covered.*
  Mathlib has finite determinant expansion and product integration, including
  `Matrix.det_apply` and `MeasureTheory.integral_fintype_prod_eq_prod`. The integrated
  determinant product and its moment specialization remain.

**Section totals** — 0 covered, 1 partly covered and 3 not covered.

## 14. Matrix distributions and latent roots

* **14.1. Gamma and Wishart laws.** *Partly covered (TauCeti).*
  TauCeti `Wishart.Basic` and `Wishart.Nonsingular` give the Gram and density models.
  `wishartGramMeasure_eq_nonsingularWishartMeasure` in `Agreement` relates them for integral
  degrees in the full-rank range. `Transforms` proves
  `integral_exp_neg_trace_mul_wishartGramMeasure` and
  `integral_exp_neg_trace_mul_nonsingularWishartMeasure`. The Gram result includes singular
  real samples. Other fields and identification with continued Riesz measures remain.

* **14.2. Zonal moments.** *Partly covered (TauCeti, DLMF).*
  TauCeti `Wishart.Moments` gives `integral_id_nonsingularWishartMeasure`.
  `Wishart.Determinant` gives `integral_rpow_det_nonsingularWishartMeasure` for real $s>r-a$.
  DLMF 6.5 gives an unnormalized real zonal integral at $Y=I$. General zonal moments and
  complex determinant moments across fields remain.

* **14.3. Noncentral law.** *Partly covered, size one only (TauCeti).*
  TauCeti `NoncentralChiSquared.Gaussian` and `Transforms` give
  `map_norm_sq_multivariateGaussian_noncentral` and `mgf_id_noncentralChiSquaredMeasure` for
  the scalar model after scaling by two. The noncentral matrix density, transform and shifted
  Gram law remain.

* **14.4. Beta law and independence.** *Partly covered (TauCeti).*
  TauCeti `Wishart.CharFun` gives `nonsingularWishartMeasure_conv_nonsingularWishartMeasure`
  at common scale. `Gamma.Beta` gives `map_div_add_prod_gammaMeasure` and
  `indepFun_div_add_gammaMeasure`, and `BetaPrime.Gamma` gives `map_div_gammaMeasure` in size
  one. Matrix beta independence and both quotient distributions remain.

* **14.5. Joint eigenvalue density.** *Partly covered, size one only (TauCeti).*
  TauCeti `Wishart.LowDimension` gives the size-one law as scaled chi-square in
  `map_symmetricFinOneEquiv_nonsingularWishartMeasure`. DLMF's Selberg and Laguerre integrals
  normalize eigenvalue weights. TauCeti has the real matrix density. The general spectral
  pushforward and its orbital average remain.

* **14.6. Largest root.** *Not covered.*
  The real Wishart measure and `matrixHypergeometric1F1` are available separately. The matrix
  interval probability and its largest-root specialization are missing.

* **14.7. Normalizing integrals on frames and subspaces.** *Partly covered, size one only
  (DLMF).*
  The one-column spherical exponential evaluation of 11.5 covers the corresponding real frame
  normalizer. TauCeti supplies quotient spaces. The general frame normalizer and two-spectrum
  projection formula remain.

**Section totals** — 0 covered, 6 partly covered and 1 not covered.

## 15. Evaluation and asymptotic formulas

* **15.1. Truncation by weight.** *Partly covered (Mathlib, TauCeti, DLMF).*
  Mathlib `regularizedHGFunCoeff_add_one` updates the scalar coefficient including its
  factorial. TauCeti `ordinaryHypergeometricCoefficient_add_one` handles the scalar Gauss
  recurrence. DLMF `hasFPowerSeriesOnBall_generalizedHypergeometric` gives the scalar
  expansion for $p\le q+1$. Its `matrixHypergeometricPFQ_eq_sum_of_neg_nat` identifies an
  exact finite weight truncation in the terminating case. `Nat.Partition.hasProd_genFun` is
  general generating-function infrastructure. The bounded-length count, general box update and
  analytic Taylor statement remain.

* **15.2. Branching.** *Partly covered (TauCeti).*
  TauCeti `Schur.Branching` proves `diagramSchurPoly_eq_sum_interlacingShapes` for the Schur
  specialization. The Jack coefficients for arbitrary parameter, reuse algorithm and
  complexity estimate are missing.

* **15.3. A truncation bound.** *Not covered.*
  Scalar exponential remainder estimates are ingredients. No integrated bound for the weight
  truncation was located. The real matrix Euler representation used here is itself admitted.

* **15.4. Large positive argument.** *Partly covered, size one only (DLMF).*
  DLMF `Confluent.AsymptoticConsequences` gives `tendsto_regularizedHGFun_mul_exp_neg_atTop`
  for the positive scalar ray, with $1/\Gamma(c)$ regularization. The negative ray is related
  by scalar Kummer transformation. Both matrix asymptotics remain.

* **15.5. Second-kind expansion.** *Partly covered, size one only (DLMF).*
  DLMF `Confluent.Asymptotics.LargeArgumentU` gives `hasAsymptoticExpansion_kummerU_of_re_pos`
  for scalar Tricomi $U$. The partition coefficients and remainder along a positive definite
  matrix ray remain.

* **15.6. Calibrated Laplace approximation.** *Not covered.*
  No calibrated matrix approximation, stationary-root construction or determinant correction
  was found. The exact scalar and matrix confluent functions do not supply this approximation.

**Section totals** — 0 covered, 4 partly covered and 2 not covered.

## Admission dependencies

Source inspection was supplemented by `#print axioms` on the compiled DLMF modules.
Among 217 distinct matrix chapter declarations checked, 25 depend on `sorryAx`.
The 22 direct admissions are distributed as follows.

* `Zonal` admits `sum_zonalPolynomial`.
* `Generalized` admits the determinant binomial formula and the three matrix
  $\,{}_3F_2$ evaluations named `matrixHypergeometric3F2_one_kummer`,
  `matrixHypergeometric3F2_one_saalschutz` and `matrixHypergeometric3F2_one_thomae`.
* `GeneralizedConfluence` admits the Euler integral for the general series.
* `Gaussian` admits the size-two diagonal formula, Euler integral, Euler and Pfaff
  transformations, summation at the identity, reflection, differential system and uniqueness.
* `Confluent` admits the first-kind Euler, Laplace and convolution integrals and Kummer
  transformation.
* `Bessel` admits the first-kind Laplace and convolution integrals, the mixed first- and
  second-kind integral and the orthogonal average.

The three additional dependencies are `sum_zonalPolynomialAtOne`,
`sum_norm_mul_zonalPolynomial_le` and `matrixHypergeometric0F0_eq_expTrace`.
All use the trace sum directly or through its consequences. The convergence
and confluence theorems cited in 7.4 and 8.4 and the zonal integrals in 6.5–6.6 pass
the axiom check without `sorryAx`. The similarly named bound
`exists_sum_norm_mul_zonalPolynomial_le` is also independent of the admission.

## Principal gaps

* **Cone analysis (1–4).** Spectral disintegration, the Jordan formulation and Riesz
  continuation would extend the real triangular integration theory to the setting of
  the synopsis. The general spherical transform and fractional operators need these
  measures and powers with their precise normalizations.
* **Polynomial theory (5–6).** The trace sum, product average, translation coefficients
  and general Jack normalization are central. The existing real zonal integral proofs
  and Schur polynomial identities cover different parts of this theory.
* **Hypergeometric and Bessel functions (7–12).** The two-spectrum theory, the matrix
  Euler recurrence, coupled differential systems, positive Bessel convolution and
  partition-indexed Laguerre basis remain open at the stated generality.
* **Applications (13–15).** The unitary orbital determinant, spectral laws for matrix
  distributions and quantitative approximation formulas require further work even
  in the classical real or complex cases.
