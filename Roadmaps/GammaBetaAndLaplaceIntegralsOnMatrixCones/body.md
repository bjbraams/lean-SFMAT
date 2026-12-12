Add roadmap: Special Functions of Matrix Argument: Gamma, Beta and Laplace Integrals on Matrix Cones

This roadmap builds the integration theory on the cone of positive definite real symmetric and
complex Hermitian matrices, for both fields at once through `RCLike`: the coordinate measure and
the invariant measure `Δ(X)^(−h) dX`, the congruence, inversion, triangular, spectral and
logarithmic changes of variables with their constants, the gamma integral with vector exponents and
its exact convergence region, the beta integrals of both kinds, the Dirichlet integral and polar
coordinates of rectangular matrices, and the Laplace transform on the tube `S + iT` (holomorphic
determinant logarithm, holomorphy, uniqueness, inversion with its constant, transforms of powers,
convolution). It also proves the determinant law
`det(P(x) y) = det(x)² det(y)` of a Euclidean Jordan algebra. It is the first of a family of
roadmaps on special functions of matrix argument, and the later ones consume it.

**Suppliers on main.**
- StandardDistributions §§6.1, 6.2, 6.3, 6.4, 6.6 (real symmetric carrier, measure and congruence
  Jacobian, Cholesky decomposition and Jacobian, real multivariate gamma integral, Gaussian Gram
  law, inversion Jacobian).
- RandomMatrices §§5.1, 5.2 (complex Hermitian measure; spectral change of variables for β = 1, 2).
- EuclideanJordanAlgebras §§1.2, 2.1, 2.3, 2.4, 3.1, 6.1, 6.2 (frames, rank, determinant,
  quadratic representation and fundamental formula, simple decomposition, Peirce constant).
- SpecialFunctionsGamma §10.3 (Mehta's integral, to fix the spectral constant).

**Open PRs.** None is consumed. Related: #5473 (JackIntegralTransforms §2.3, radial Laplace
inversion in eigenvalue coordinates), named in Scope and ownership.

**Tau Ceti at the pin.** Consumed: the coordinate measures of both fields, the complex congruence
Jacobian `MeasureTheory.lintegral_comp_selfAdjointConjugate`, the real congruence Jacobian,
spectral integration with an unspecified constant, Haar probability on unitary groups and the
real multivariate gamma function.

**Later roadmaps of the family** that consume this one (named by content in the README): Riesz
distributions and fractional integrals on matrix cones, zonal polynomials, hypergeometric
functions, Gauss and confluent functions, Bessel functions and Hankel transforms of matrix
argument, and matrix-variate distributions and latent roots.

**Targets.** 31 headlines carry a Lean name, with 32 Lean statements (`coordVolume_real` and
`coordVolume_complex` share one headline); `Suggested.lean` has 27 `sorry`. Five statements
(`charpoly_sqrtConj_swap`, `coordVolume_real`, `coordVolume_complex`, `coneGamma_real`,
`coneGamma_add_one`) are proved in the file. It compiles against Lean 4.37.0-rc1, Mathlib 9a422c5
and Tau Ceti f98bd9c.

**Prior formalization.** lean-SFMAT (commit 2e824fb) proves the matrix determinant law and the real
triangular decomposition (`SFMAT/Cone/Geometry.lean`), the spectral interchange of symmetrized
products (`SFMAT/Cone/Products.lean`) and the pointwise identity behind logarithmic coordinates
(`SFMAT/Integration/Spectral.lean`). lean-DLMF (commit a598bd8b) proves in `DLMF/MatrixArgument/`
the real symmetric gamma integrals (scalar and vector), scalar beta integrals of both kinds,
inversion on the cone, Laplace transforms of powers at real points and holomorphy, inversion and
convolution of the Laplace transform under an exponential envelope. Neither treats the complex
Hermitian case.

🤖 Generated with [Claude Code](https://claude.com/claude-code)
