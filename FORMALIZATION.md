# Lean declarations by gap family

Each row links one representative theorem for a family in [GAPS.md](GAPS.md).
The [synopsis](SYNOPSIS.md) gives the full mathematical statements. Section 5.3
supplies the partition conventions and is already covered. The common definitions
are exported by [SFMAT.Basic](SFMAT/Basic.lean). All names below are in `SFMAT`.

The main model uses real symmetric matrices and coordinate Lebesgue measure.
Section 1.1 treats quaternionic dimension and section 13 uses the unitary
specialization or general measure spaces. The scope column describes the linked
result. A family can include further assertions, other fields and wider parameter
ranges. Proof status applies only to the named theorem. An admitted theorem
has a Lean statement with a `sorry` proof.

## Cones, measures and transforms

| Family | Lean theorem | Scope | Proof |
|---|---|---|---|
| 1.1 Matrix cones | [`finrank_hermitian_quaternion`](SFMAT/Cone/Dimension.lean) | Dimension over the reals | Proved |
| 1.2 Spectral calculus | [`posSemidef_iff_trace_nonneg`](SFMAT/Cone/Geometry.lean) | Self-duality for the trace pairing | Proved |
| 1.3 Congruence and the symmetric space | [`congr_orbit_eq_iff`](SFMAT/Cone/Geometry.lean) | Fibres of the congruence orbit map | Proved |
| 1.4 Jordan formulation | [`det_quadraticRep`](SFMAT/Cone/Geometry.lean) | Determinant of the action Y ↦ XYX | Proved |
| 1.5 Product arguments | [`charpoly_sand_swap`](SFMAT/Cone/Products.lean) | Spectrum with multiplicity, including singular factors | Proved |
| 1.6 Generalized powers | [`vectorPower_lower_congr`](SFMAT/Cone/Geometry.lean) | Lower triangular relative invariance | Admitted |
| 2.1 Measures and Jacobians | [`eval_inversion`](SFMAT/Integration/Inversion.lean) | Inversion Jacobian | Admitted |
| 2.2 Triangular coordinates | [`cholesky_change`](SFMAT/Integration/Coordinates.lean) | Triangular Jacobian | Admitted |
| 2.3 Spectral integration | [`integral_spectral`](SFMAT/Integration/Spectral.lean) | Unordered spectra | Admitted |
| 2.4 Logarithmic coordinates | [`logRadial_weight`](SFMAT/Integration/Spectral.lean) | Radial weight after exponentiation | Proved |
| 2.5 Stiefel and Grassmann spaces | [`polar_integral`](SFMAT/Integration/Coordinates.lean) | Rectangular polar decomposition | Admitted |
| 3.1 Gamma function of the cone | [`gammaVec_integrable_iff`](SFMAT/GammaBeta/Vector.lean) | Necessary and sufficient vector inequalities | Admitted |
| 3.2 Beta integral of the first kind | [`beta_scaled`](SFMAT/GammaBeta/Vector.lean) | Arbitrary positive upper endpoint | Admitted |
| 3.3 Beta integral of the second kind | [`betaPrime_integral`](SFMAT/GammaBeta/Integrals.lean) | Integral on the full cone | Admitted |
| 3.4 Dirichlet integral | [`dirichlet_integral`](SFMAT/GammaBeta/Vector.lean) | One residual coordinate | Admitted |
| 3.5 Determinant differential operator | [`detDeriv_det_cpow`](SFMAT/GammaBeta/Differentiation.lean) | Cayley identity | Admitted |
| 3.6 Riesz distributions | [`riesz_convolution`](SFMAT/GammaBeta/Vector.lean) | Density range only | Admitted |
| 3.7 Positivity and rank | [`gamma_probability_iff`](SFMAT/Distributions/Characterization.lean) | Positivity set via normalized Laplace transforms | Admitted |
| 4.1 Tube domain | [`analyticAt_laplace`](SFMAT/Laplace/Analysis.lean) | Analyticity for all positive damping matrices | Admitted |
| 4.2 Inversion | [`laplace_inversion`](SFMAT/Laplace/Analysis.lean) | Continuity points and an integrable slice | Admitted |
| 4.3 Powers under the transform | [`laplace_vectorPower`](SFMAT/Laplace/Vector.lean) | Real positive transform argument | Admitted |
| 4.4 Cone convolution | [`laplace_convolution`](SFMAT/Laplace/Analysis.lean) | Almost everywhere existence and product rule | Admitted |
| 4.5 Riemann–Liouville integral | [`fractional_add`](SFMAT/Laplace/Analysis.lean) | Semigroup on continuous compactly supported inputs | Admitted |
| 4.6 Kober integrals | [`kober_right`](SFMAT/Laplace/Powers.lean) | Right multiplier, with the left in the same file | Admitted |

## Polynomials and series

| Family | Lean theorem | Scope | Proof |
|---|---|---|---|
| 5.1 Spherical mean | [`spherical_product`](SFMAT/Spherical/Mean.lean) | Product formula on the open cone | Admitted |
| 5.2 Spherical transform | [`sphericalTransform_star`](SFMAT/Spherical/Transform.lean) | Compactly supported radial functions | Admitted |
| 5.4 Spherical polynomials | [`spherical_basis`](SFMAT/Spherical/Basis.lean) | Unique coordinates on diagonal spectra | Admitted |
| 5.5 Zonal normalization | [`sum_zonal`](SFMAT/Spherical/Polynomials.lean) | Trace normalization | Admitted |
| 5.6 Jack parameter and eigenoperator | [`zonal_eigen`](SFMAT/Spherical/Jack.lean) | Jack parameter two, simple spectrum | Admitted |
| 5.7 Generalized factorials | [`shifted_addBox`](SFMAT/Spherical/Factorials.lean) | Arbitrary row shift, including zeros | Proved |
| 5.8 Hook products | [`zonal_one`](SFMAT/Zonal/Translation.lean) | Identity value via the hook formula at parameter two | Proved |
| 6.1 Degree two | [`zonal_two`](SFMAT/Zonal/Translation.lean) | One-row quadratic, with the two-row case alongside | Admitted |
| 6.2 Averaging a product | [`zonal_average`](SFMAT/Zonal/Integrals.lean) | Nonnegative arguments | Admitted |
| 6.3 Generalized binomial coefficients | [`sum_binomial_weight`](SFMAT/Zonal/Translation.lean) | Fixed-weight sum of translation coefficients | Admitted |
| 6.4 Exponential and binomial expansions | [`hasSum_binomial`](SFMAT/Hypergeometric/Expansions.lean) | Strict symmetric contractions | Admitted |
| 6.5 Laplace integral of a zonal polynomial | [`laplace_zonal`](SFMAT/Zonal/Integrals.lean) | Normalized Riesz density | Admitted |
| 6.6 Beta integral of a zonal polynomial | [`beta_zonal`](SFMAT/Zonal/Integrals.lean) | Normalized beta average | Admitted |
| 7.1 Parameters | [`weight_cancel`](SFMAT/Hypergeometric/Coefficients.lean) | Cancellation of a common regular parameter | Proved |
| 7.2 One argument | [`pfq_linear`](SFMAT/Hypergeometric/Expansions.lean) | Formal linear coefficient | Proved |
| 7.3 Two arguments | [`pfq₂_average`](SFMAT/Hypergeometric/Convergence.lean) | Averaging in the entire case | Admitted |
| 7.4 Convergence | [`pfq_summable`](SFMAT/Hypergeometric/Convergence.lean) | Absolute convergence for p ≤ q | Admitted |
| 7.5 Termination and rank reduction | [`term_pad_zero`](SFMAT/Hypergeometric/Reduction.lean) | Rank reduction weight by weight | Admitted |
| 7.6 Scalar multiples of the identity | [`pfq_scalar_binomial`](SFMAT/Hypergeometric/Expansions.lean) | Scalar matrices in the unit disk | Admitted |
| 8.1 Laplace recurrence | [`laplace_pfq`](SFMAT/Recurrences/Integrals.lean) | Open convergence range | Admitted |
| 8.2 Beta recurrence | [`beta_pfq`](SFMAT/Recurrences/Integrals.lean) | Entire case | Admitted |
| 8.3 Two-argument Laplace recurrence | [`laplace_pfq₂`](SFMAT/Recurrences/Integrals.lean) | Transformed series entire | Admitted |
| 8.4 Confluence | [`pfq_upper_limit`](SFMAT/Recurrences/Confluence.lean) | Pointwise limit, with the lower limit alongside | Admitted |

## Special functions and Hankel theory

| Family | Lean theorem | Scope | Proof |
|---|---|---|---|
| 9.1 Euler integral | [`gauss_euler`](SFMAT/Gauss/Summation.lean) | Euler integral in the series domain | Admitted |
| 9.2 Gauss summation | [`gauss_at_one`](SFMAT/Gauss/Summation.lean) | Convergent sum at the identity | Admitted |
| 9.3 Pfaff and Euler transformations | [`gauss_pfaff`](SFMAT/Gauss/Transformations.lean) | Intersection of the two series domains | Admitted |
| 9.4 Terminating summation | [`gauss_neg_nat_at_one`](SFMAT/Gauss/Summation.lean) | Terminating sum | Admitted |
| 9.5 Differential system | [`gauss_system`](SFMAT/Gauss/Transformations.lean) | Distinct eigenvalues in the unit disk | Admitted |
| 10.1 First kind | [`kummer_transform`](SFMAT/Confluent/Kummer.lean) | Admissible lower parameter | Admitted |
| 10.2 Confluent system | [`kummer_system`](SFMAT/Confluent/Systems.lean) | Distinct real eigenvalues | Admitted |
| 10.3 Second kind | [`psi_zero`](SFMAT/Confluent/Systems.lean) | Convergence and value at the origin | Admitted |
| 10.4 Second-kind transformation | [`psi_transform`](SFMAT/Confluent/Systems.lean) | Both integral representations convergent | Admitted |
| 10.5 Laplace pair | [`laplace_kummer`](SFMAT/Recurrences/Confluence.lean) | Positive difference of the arguments | Admitted |
| 11.1 First kind | [`besselJ_scalar`](SFMAT/Hypergeometric/Reduction.lean) | Rank-one normalized power series | Admitted |
| 11.2 Bessel system | [`bessel_system`](SFMAT/Bessel/Systems.lean) | Distinct real eigenvalues | Admitted |
| 11.3 Laplace characterization | [`laplace_besselJ`](SFMAT/Bessel/Transforms.lean) | Laplace evaluation | Admitted |
| 11.4 Sonine integral | [`sonine`](SFMAT/Bessel/Transforms.lean) | Beta average | Admitted |
| 11.5 Stiefel integral | [`stiefel_fourier`](SFMAT/Bessel/Frames.lean) | Characteristic function of a uniform frame | Admitted |
| 11.6 Product formula | [`bessel_product`](SFMAT/Bessel/Convolution.lean) | Matrix ball average | Admitted |
| 11.7 Bessel convolution | [`besselConv_assoc`](SFMAT/Bessel/Convolution.lean) | Associativity on point masses | Admitted |
| 11.8 Second kind | [`besselK_reflect`](SFMAT/Bessel/Systems.lean) | Reflection of order | Admitted |
| 11.9 Two scales and Mellin integral | [`mellin_besselK`](SFMAT/Bessel/Systems.lean) | Mellin integral in the common gamma range | Admitted |
| 12.1 Hankel transform | [`exists_hankel`](SFMAT/Laguerre/Hankel.lean) | Unitary involution represented on test functions | Admitted |
| 12.2 Rectangular Fourier transform | [`fourier_gram`](SFMAT/Bessel/Frames.lean) | Integrable rectangular radial functions | Admitted |
| 12.3 Laguerre polynomials | [`laguerre_zero`](SFMAT/Laguerre/Polynomials.lean) | Value for every partition | Admitted |
| 12.4 Laplace image | [`laplace_laguerre`](SFMAT/Laguerre/Polynomials.lean) | Positive Laplace argument | Admitted |
| 12.5 Orthogonality | [`laguerre_orthogonal`](SFMAT/Laguerre/Polynomials.lean) | Pairing and squared norms | Admitted |
| 12.6 Hankel eigenfunctions | [`hankel_laguerre`](SFMAT/Laguerre/Polynomials.lean) | Eigenvalue by weight parity | Admitted |
| 12.7 Rectangular partitions | [`laguerre_rectangle`](SFMAT/Laguerre/Polynomials.lean) | Reduction to the terminating Kummer formula | Admitted |

## Determinants, distributions and computation

| Family | Lean theorem | Scope | Proof |
|---|---|---|---|
| 13.1 Schur polynomials | [`schur_at_one`](SFMAT/Unitary/Alternants.lean) | Continuous extension and hook-content value | Admitted |
| 13.2 Determinant of scalar functions | [`pfq_det`](SFMAT/Unitary/Alternants.lean) | Distinct eigenvalues in the open region | Admitted |
| 13.3 Harish-Chandra–Itzykson–Zuber integral | [`unitary_exp`](SFMAT/Unitary/Orbital.lean) | Haar probability, distinct spectra and nonzero scale | Admitted |
| 13.4 Andréief identity | [`integral_det_mul_det`](SFMAT/Unitary/Andreief.lean) | Sigma-finite measure and integrable pair products | Admitted |
| 14.1 Gamma and Wishart laws | [`gammaDensity_laplace`](SFMAT/Distributions/Gamma.lean) | Nonsingular scale and density range | Admitted |
| 14.2 Zonal moments | [`gammaDensity_zonal`](SFMAT/Distributions/Gamma.lean) | Zonal moment | Admitted |
| 14.3 Noncentral law | [`noncentral_laplace`](SFMAT/Distributions/Transforms.lean) | Unit scale | Admitted |
| 14.4 Beta law and independence | [`gamma_beta_independent`](SFMAT/Distributions/Characterization.lean) | Factorization against bounded continuous tests | Admitted |
| 14.5 Joint eigenvalue density | [`gamma_spectrum`](SFMAT/Distributions/Characterization.lean) | Bounded invariant tests | Admitted |
| 14.6 Largest root | [`gammaDensity_interval`](SFMAT/Distributions/Gamma.lean) | General positive upper endpoint | Admitted |
| 14.7 Normalizing integrals on frames and subspaces | [`projection_normalizer`](SFMAT/Distributions/Transforms.lean) | Uniform projections | Admitted |
| 15.1 Truncation by weight | [`weight_addBox`](SFMAT/Computation/Weights.lean) | Coefficient update without dividing by the numerator | Proved |
| 15.2 Branching | [`zonal_branch`](SFMAT/Spherical/Jack.lean) | Interlacing at Jack parameter two | Admitted |
| 15.3 A truncation bound | [`kummer_tail`](SFMAT/Computation/Truncation.lean) | Positive semidefinite argument | Admitted |
| 15.4 Large positive argument | [`kummer_large_neg`](SFMAT/Computation/Asymptotics.lean) | Negative ray, with the positive ray alongside | Admitted |
| 15.5 Second-kind expansion | [`psi_remainder`](SFMAT/Computation/Asymptotics.lean) | Finite inverse-power remainder | Admitted |
| 15.6 Calibrated Laplace approximation | [`saddleRoot_unique`](SFMAT/Computation/SaddlePoint.lean) | Interior stationary point | Proved |
