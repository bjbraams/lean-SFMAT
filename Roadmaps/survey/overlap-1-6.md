# Ownership survey: GAPS.md §§1–6

Sections: 1 cones, 2 integration, 3 gamma/beta/Riesz, 4 Laplace and fractional integration,
5 spherical functions and zonal polynomials, 6 polynomial identities and integral formulas
(37 gap families; 5.3 is the covered partition prerequisite).

Commits read: roadmap repo `upstream/main` (fetched 2026-12-12); Tau Ceti pin `2fd255d`
(2026-11-04) and latest `origin/main` `f2e4a00` (2026-12-12); lean-DLMF `7c949a24`;
SFMAT status from `FORMALIZATION.md`. "pin" / "latest only" says whether a Tau Ceti declaration
exists at `2fd255d` or only after it (checked by `git grep` of the declaration line).

Abbreviations for roadmaps on main: **EJA** EuclideanJordanAlgebras; **SD** StandardDistributions;
**RM** RandomMatrices; **JIT** JackIntegralTransforms; **MP** MacdonaldPolynomials; **FGP**
FiniteGelfandPairsAndZonalPolynomials; **GM** SpecialFunctionsGroupModels; **OMF**
OperatorMonotoneFunctionsAndMatrixMeans; **RSLG** RealSemisimpleLieGroups; **SFG**
SpecialFunctionsGamma; **IWM** RiemannHypothesisForDirichletLFunctions/IntegralWeylModulesOfGeneralLinearGroups;
**SMF** SiegelModularForms.

## Table

| # | Family | Owners on main (section, extent) | Open PRs | Tau Ceti (pin / latest) | lean-DLMF `MatrixArgument` | SFMAT anchor, status |
|---|---|---|---|---|---|---|
| 1.1 | Matrix cones | **EJA §0.2** proves `dim Herm_n(K) = n + (dim K)·n(n−1)/2` for K = ℝ, ℂ, ℍ, and §6.4 tabulates rank, `d`, dimension for the three models: **full**. SD §6.1: real carrier dimension (consumed name) | — | `finrank_symmetricMatrix` pin; `finrank_hermitianMatrix` latest only | `SymMatrix`, `posDefCone`, `matrixInterval` (Basic.lean, 0 sorry) | `finrank_quaternionHermitian`, Proved |
| 1.2 | Spectral calculus | **EJA §§1.2, 2.3–2.5, 3.3**: spectral theorem in every EJA (so `Herm_n(ℍ)`), spectral `det`/`tr`, square root, cone self-dual (`squares_selfDual`); §6.4 identifies with Mathlib eigenvalues/`det`/`PosSemidef` for ℝ, ℂ only. **Partly**: the quaternionic diagonalization `k·diag·k*` with `k ∈ Sp(m)` and the Moore-determinant identification are not stated | — | `inner_eq_trace_mul` pin; `inner_eq_re_trace_mul`, `closure_posDefMatrix` latest only | — | `posSemidef_iff_trace_nonneg`, Proved |
| 1.3 | Congruence, symmetric space | **EJA §3.4** transitivity of `G(Ω)` and `g = P(x)k`; **OMF §§7.1–7.4** affine-invariant distance on Hermitian PD matrices, congruence invariance, geodesic `A #ₜ B` (`riemDist_wgm`); **RSLG §5.2** Check `GL_n(ℝ)/O(n) ≅` PD matrices, §5.3 metric and geodesics of general `G/K`. **Mostly owned**; stabilizer for ℍ and the metric `tr(X⁻¹UX⁻¹W)` as stated are not | — | `cholesky_mul_transpose`, `posDef_symmetricCongruence_iff` pin | — | `mul_transpose_eq_mul_transpose_iff`, Proved |
| 1.4 | Jordan formulation | **EJA §§0.2, 3.1 (P(x), fundamental formula, `P(x)y = xyx` in `Herm_n(K)`), 3.3–3.4, 5 (Koecher–Vinberg), 6**: **full except** `Δ(P(X)Y) = Δ(X)²Δ(Y)` (not stated in EJA; FK Prop. III.4.2) | — | `det_symmetricCongruence_apply` pin; `Algebra/Jordan/Peirce.lean`, `TraceForm.lean` latest only (EJA README says Tau Ceti has them; at the pin only `Jordan/Derivation.lean`) | — | `det_mul_mul_self`, Proved |
| 1.5 | Product arguments | none; OMF §7.1 uses `Matrix.charpoly_mul_comm` as an ingredient | — | — (Mathlib `charpoly_mul_comm`, `det_one_sub_mul_comm`) | — | `charpoly_sqrtConj_swap`, Proved |
| 1.6 | Generalized powers | none. IWM (main) proves the Fischer norm of `∏Δ_k^{a_{k−1}−a_k}` on general matrices, natural exponents: ingredient | — | `choleskyEquiv`, `eq_cholesky_of_mul_transpose_self_eq` pin | `leadingMinorPowProd_lower_conj` (natural indices), 0 sorry | `vectorPower_lower_congr`, Admitted |
| 2.1 | Measures, Jacobians | **SD §6.1** (real: `symmetricLebesgue`, volume comparison, congruence Jacobian `(det C)^(p+1)`), **SD §6.6** (real inversion Jacobian): **real case owned**. **RM §5.1**: complex Hermitian product Lebesgue and its relation to trace volume. Quaternion, `d_*X` invariance: unowned | — | real names pin (`map_symmetricCongruence_symmetricLebesgue`, `abs_det_fderiv_symmetricInv`, `map_symmetricInv_symmetricLebesgue`, …); `hermitianLebesgue`, `volume_hermitianMatrix_eq_smul_hermitianLebesgue`, complex congruence `lintegral_eq_enorm_det_pow_mul_lintegral_comp_selfAdjointConjugate_conjTranspose` latest only | `setIntegral_posDefCone_inv` (MatrixIntegrals.lean, 0 sorry) | `hasIntegralOn_inv`, Admitted |
| 2.2 | Triangular coordinates | **SD §6.2**: real Cholesky Jacobian `2^p ∏ L_ii^(p−i)` and pushforward: **real owned**. ℂ, ℍ unowned | — | `abs_det_fderiv_choleskyReconstructionCoordinates`, `integral_posDef_symmetricLebesgue` pin | `hasIntegralOn_multivariateGammaVecIntegrand` (0 sorry) | `hasIntegral_cholesky`, Admitted |
| 2.3 | Spectral integration | **RM §5.2**: spectral change of variables for β = 1, 2 with null set, stabilizer, `n!`, Haar factor; constant via Gaussian Selberg; **RM §5.4** Weyl integration on `U(n)`; **SFG §10.3** Mehta integral (constant). **Real and complex owned**; ℍ (β = 4) and the general `orbitMean` form unowned | — | `measurePreserving_hermitianConj_hermitianLebesgue`, `measurePreserving_symmetricConj_symmetricLebesgue` latest only | `orthogonalHaar` (Basic.lean) | `hasIntegral_spectral`, Admitted |
| 2.4 | Logarithmic coordinates | none | — | — | — | `abs_vandermonde_exp_mul_exp`, Proved |
| 2.5 | Stiefel, Grassmann, polar | none for the polar formula. SD §6.4 owns the real Gaussian-Gram Wishart law (Gram pushforward, ν ≥ p) = 2.5 integrated against a Gaussian: ingredient. StiefelPolarRetraction is optimization only | — | `wishartGramMeasure_eq_nonsingularWishartMeasure` pin; `unitaryQuotientHomeomorph`, `unitaryStabilizerHomeomorph`, `exists_restrict_map_hermitianGram_eq` (complex square Gram density near `I`), `unitaryGroupVolume` latest only | — | `hasIntegralOn_polar`, Admitted |
| 3.1 | Gamma of the cone | **SD §6.3**: real `Γ_p(a)` for real `a > (p−1)/2`, scale companion, divergence for non-PD rate: **real scalar-parameter owned**. Complex/vector parameters, the `iff`, ℂ, ℍ unowned. JIT §2.1a: eigenvalue form `Γ_n(k;μ)` for every `k > 0` | — | `integral_posDef_multivariateGamma`, `not_integrableOn_posDef_det_rpow_mul_exp_neg_trace_mul` pin | `multivariateGamma_eq_integral`, `multivariateGammaVec_eq_integral` (complex params, real cone, 0 sorry) | `coneGammaVec_integrable_iff`, Admitted |
| 3.2 | Beta, first kind | none at matrix level. SFG §10.2 Selberg = eigenvalue form; RM §5.3 Jacobi ensembles β = 1, 2 (normalizations): ingredients | #4351 WilksLambda (scalar beta products only) | `integral_pow_betaMeasure_eq_prod` pin (scalar) | `multivariateBeta_eq_integral` (interval (0,I), 0 sorry) | `coneBeta_integral_interval`, Admitted |
| 3.3 | Beta, second kind | none | — | `integral_rpow_mul_one_add_rpow` pin (size one) | `multivariateBeta_eq_integral_posDefCone` (0 sorry) | `coneBetaPrime_integral`, Admitted |
| 3.4 | Dirichlet integral | none at matrix level; SD §5.6 scalar Dirichlet | — | `lintegral_dirichletChartPDF_eq_one` pin (scalar) | — | `dirichlet_integral`, Admitted |
| 3.5 | Cayley operator | none for symmetric/Hermitian `Δ(∂)Δ^s`. **IWM** (main) owns the Capelli identity `det(x)·det(∂)` on `R[x]` for square matrices and `Δ_K(∂)Δ_K v_a = ∏(a_i+K−i)v_a`: ingredient (general-matrix, natural exponents) | — | — | — | `cayleyOperator_detPow`, Admitted |
| 3.6 | Riesz distributions | none (Mathlib has distributions, per PDE README "From Mathlib") | — | — | — | `riesz_convolution`, Derived (density range) |
| 3.7 | Positivity (Gindikin) | none for the theorem. SD §6.4 owns singular Gaussian-Gram Wishart laws (discrete real Riesz measures `a = j/2` up to tilt): ingredient | — | `ae_rank_eq_wishartGramMeasure`, `support_wishartGramMeasure_of_posDef` latest only | — | `exists_gamma_probability_iff`, Admitted |
| 4.1 | Tube domain | none. SMF §0.3 defines `ℍ[g]` (tube over the real symmetric cone, rotated) with openness/convexity only | — | — | `matrixLaplaceTransform_integrableOn_analyticOnNhd` (strict envelope, 0 sorry) | `analyticAt_laplace`, Admitted |
| 4.2 | Inversion | none at matrix level | **#5473** (JIT §2.3, open): Dunkl–Laplace L¹ inversion, vertical-line injectivity, Post–Widder in eigenvalue (type-A) coordinates: radial analogue only | — | `matrixLaplaceTransform_inversion` (0 sorry) | `laplace_inversion`, Admitted |
| 4.3 | Powers under transform | **SD §6.3** companion `Matrix.PosDef.integral_det_rpow_mul_exp_neg_trace_inv_mul` (real scalar power, real PD rate): **real scalar owned**. JIT §1.2a: eigenvalue form `L_k[Δ^{μ}] = Γ_n Δ(z)^{−μ}` for complex `z`. Vector weights, complex tube unowned | — | `integral_det_rpow_mul_exp_neg_trace_inv_mul` pin; `integral_cpow_mul_exp_neg_mul_Ioi_of_re_pos` latest only | `hasIntegralOn_laplace_det_cpow`, `hasIntegralOn_laplace_leadingMinorPowProd` (0 sorry) | `laplace_vectorPower`, Admitted |
| 4.4 | Cone convolution | none | #3470 (ours) scalar RL Laplace rule: m = 1 analogue | — | `matrixLaplaceTransform_matrixConvolution` (0 sorry) | `laplaceSlice_coneConvolution`, Admitted |
| 4.5 | Riemann–Liouville | none at matrix level | **#3470** FractionalCalculusAndMittagLeffler (ours, open) §1.1, §1.3: scalar semigroup and Laplace rule = `m = 1` case | — | `matrixConvolution` def | `coneConvolution_riesz_add`, Admitted |
| 4.6 | Kober integrals | none (no "Kober" target on main or in #3470) | — | — | — | `kober_right_integral`, Admitted |
| 5.1 | Spherical mean | none for `φ_s` on the cone. **GM §5.2** owns the abstract spherical functional equation (`isSphericalFunction_iff`): ingredient. RSLG excludes spherical functions (Scope) | — | — | `zonalPolynomial_conj` (invariance) | `spherical_product`, Admitted |
| 5.2 | Spherical transform | **GM §5.1** (Gel'fand criterion via anti-automorphism, symmetric pairs) and **§5.2** (`sphericalTransform_conv`): **generic theorem owned**; cone instance with `d_*X` and the gamma value unowned | — | — | — | `sphericalTransform_radialConvolution`, Admitted |
| 5.4 | Spherical polynomials | none for the matrix-entry basis and the fixed line. MP §3.1 Jack basis (symmetric-function side) | — | Kostka/Schur triangularity pin (`schurPoly_eq_sum_kostkaNumber_smul_msymm`) | `zonalPolynomial_exists_symmetric`, `zonalPolynomial_eq_diagonal_eigenvalues`, `zonalPolynomial_smul` (0 sorry) | `existsUnique_spherical_coeffs`, Admitted |
| 5.5 | Zonal normalization | **JIT §1.2**: `Σ_{|λ|=m} C_λ = p₁^m`, `C_λ = u_λP_λ`, `C_λ(1^n) > 0` for all `k > 0`; **JIT §1.1a**: monomial coefficients of `P_λ` nonnegative. **Owned in eigenvalue variables**; matrix-entry form, PSD sign and rank-vanishing criterion unowned | — | — | `sum_zonalPolynomial` **admitted** (Zonal.lean:573); `zonalPolynomial_nonneg` PD real (0 sorry) | `sum_zonal`, Admitted |
| 5.6 | Jack parameter, eigenoperator | **MP §3.1**: Jack `P^(α)` from Sekiguchi operators, triangular, eigen: **Jack side owned**; **FGP §3.2**: `Z_λ = J_λ^(2)` (finite-Gelfand zonal). Identification of the matrix average `C_κ` with Jack at `α = 1/θ` unowned | — | `kostkaNumber_self`, `dominates_of_kostkaNumber_ne_zero` pin | — | `zonal_diagonal_eigen`, Admitted |
| 5.7 | Generalized factorials | **JIT Conventions** define `[a]_λ^k = ∏(a−k(j−1))_{λ_j}` and use `Γ_n(k;μ)[μ]_λ = Γ_n(k;λ+μ)` (§2.2, #5473): notation owned; box rule not stated (S) | #5473 uses it | — | `partitionalShiftedFactorial`, `multivariateGammaVec_add_div` (0 sorry) | `partitionPochhammer_update_succ`, Proved |
| 5.8 | Hook products | **JIT §1.1a** `c_λ`, `c′_λ`, `⟨P,P⟩ = c′/c`, `P_λ(1^n)`; **JIT §1.2** `u_λ = α^m m!/c′_λ`: **full** (gives both displayed formulas). FGP §3.2: α = 2 hook norm | — | `armLength`, `legLength`, `hookLength`, `standardCount_eq_factorial_div_prod_hookLength` pin | `zonalPolynomialAtOne_single` (one row, 0 sorry) | `zonal_one`, Proved |
| 6.1 | Degree two | no target; JIT Checks (`C_(2)+C_(1,1) = p₁²` at n = 2) and MP §3 Examples (`J_(2) = p₁²+αp₂`, `J_(1,1) = p₁²−p₂`) | — | — | `zonalPolynomial_fin_one` | `zonal_two`, Admitted |
| 6.2 | Averaging a product | none | — | — | — | `hasIntegral_zonal_sqrtConj`, Admitted |
| 6.3 | Generalized binomial coefficients | none (LaguerreJacobi "generalized binomial" is scalar `ascPochhammer`) | — | — | — | `sum_binomial_eq_choose`, Admitted |
| 6.4 | Exp and binomial expansions | **JIT §1.2**: Jack `1F0` binomial `Σ[a]_λ C_λ(w)/|λ|! = Δ(1−w)^{−a}` for `Σ|w_i| < 1`, all `a`, plus majorant: **owned in eigenvalue variables on the smaller domain**; spectral-radius domain and matrix form unowned | — | — | `matrixHypergeometric0F0_eq_expTrace` derived from admitted trace sum; `matrixHypergeometric1F0_eq_det_cpow` admitted | `hasSum_pfqTerm_binomial`, Admitted |
| 6.5 | Laplace integral of a zonal | **JIT §2.1a** (Jack-inserted Laguerre, unit rate) and **§2.2** (Macdonald/Brennecken–Rösler: `∫ J_k(−z,x)P_λΔ^{μ−μ₀−1}ω = Γ_n(λ+μ)P_λ(1/z)Δ(z)^{−μ}`): **eigenvalue form with `Y = I` owned, all `k > 0`**; free `Y` and matrix form unowned | #5473 extends §2.2 | — | `hasIntegralOn_zonalPolynomial_laplace` (`Y = I`, real, 0 sorry) | `laplace_zonal`, Admitted |
| 6.6 | Beta integral of a zonal | **JIT §2.1** Kadell (Jack-inserted Selberg): **eigenvalue form with `Y = I` owned**; arbitrary Hermitian `Y` and matrix form unowned | — | `integral_pow_betaMeasure_eq_prod` pin (scalar) | `hasIntegralOn_zonalPolynomial_beta` (PD real `Y`, 0 sorry) | `beta_zonal`, Admitted |

Evidence notes.
- EJA: `git show upstream/main:TauCetiRoadmap/EuclideanJordanAlgebras/README.md`, §0.2 (models, dimension),
  §§2.4–2.5, §3.1 (fundamental formula, `P(x)y = xyx`), §3.3 (`squares_selfDual`), §3.4, §6.4 (table).
  No occurrence of a determinant law for `P(x)`, of integration over the cone or of a gamma function
  (`grep -i 'det *(P\|gamma\|laplace'`); §5.1 integrates only for the Koecher–Vinberg characteristic function.
- SD Layer 6, lines 2438–3060 of its README: §6.1 carrier/Jacobians, §6.2 Cholesky, §6.3 `Γ_p`, §6.4–6.6 Wishart.
- RM Layer 5 (§§5.1–5.4) and Scope ("Here: matrix-coordinate Jacobians, Weyl's integration formula on `U(n)`").
- JIT §§1.1a, 1.2, 1.2a, 2.1, 2.1a, 2.2 (on main); #5473 adds §2.3 only.
- MP §3.1; FGP §3.2; GM §§5.1–5.2; OMF Layer 7; RSLG §5.2 Checks and Scope ("spherical functions and harmonic analysis on `X`" outside).
- IWM: Capelli identity and leading-minor norm targets (README lines ~286–300).
- #3199 QuadraticFormsAndMultivariateTests and #4351 WilksLambdaAndMANOVA consume Wishart/beta laws; neither owns a family of §§1–6. #3508 (AsymptoticExpansions multivariate Laplace) concerns Hessian Laplace method (§15.6 territory), nothing in §§1–6.
- lean-DLMF: the only `sorry` in `Zonal.lean` is `sum_zonalPolynomial`; it is used by `Generalized.lean`
  (`sum_zonalPolynomialAtOne`, `matrixHypergeometric0F0_eq_expTrace`), not by the `Zonal.lean` Laplace and beta theorems.
  `GammaBeta/*`, `MatrixIntegrals.lean`, `Zonal/Beta.lean`, `Zonal/MeanValue.lean`, `Basic.lean` have no `sorry`.

## Split proposal

**Consumed, not restated (owned on main).** 1.1 (EJA §0.2); 1.2 except the quaternionic `Sp(m)`
diagonalization (EJA §§2.3–3.3); 1.3 (EJA §3.4, OMF §7, RSLG §5.2–5.3); 1.4 except the determinant
law (EJA); the real cases of 2.1, 2.2, 3.1 (real parameter) and 4.3 (real power) (SD §§6.1–6.3, 6.6);
the real and complex cases of 2.3 (RM §5.2); 5.5, 5.7, 5.8 in eigenvalue variables (JIT §§1.1a–1.2);
the Jack side of 5.6 (MP §3.1, FGP §3.2); the generic Gel'fand/spherical-transform theorems used by
5.1–5.2 (GM §5); the eigenvalue forms of 6.4, 6.5, 6.6 at `Y = I` (JIT §§1.2, 2.1–2.2).

**Roadmap A, "Gamma, beta and Laplace integrals on the matrix cones"** (about 30 headlines). The
three models `Herm_m(𝔽)` with the quaternionic model taken from EJA §0.2. Families: the determinant
law of 1.4; 1.5; 1.6; 2.1 for ℂ, ℍ and the invariance of `d_*X`; 2.2 for ℂ, ℍ; 2.3 for ℍ and the
orbital-mean form; 2.4; 2.5; 3.1 (vector and complex parameters, the `iff`); 3.2; 3.3; 3.4; 4.1;
4.2; 4.3 (vector weights, complex tube); 4.4. Consumes SD Layer 6, EJA, RM §§5.1–5.2, SFG §10.3.

**Roadmap B, "Riesz distributions and fractional integration on the cones"** (about 20 headlines).
3.5, 3.6, 3.7, 4.5, 4.6. Consumes A (gamma, beta, Laplace power, convolution), Mathlib
distributions, IWM's Capelli identity as a proof input for 3.5, SD §6.4 Gram laws for 3.7, and the
scalar case of 4.5 from FractionalCalculusAndMittagLeffler once #3470 is merged (cite as prose
until then).

**Roadmap C, "Spherical functions and zonal polynomials of matrix argument"** (about 30–35
headlines; may split into C1 = 5.x, 6.1, 6.3 and C2 = 6.2, 6.4–6.6 if too large). 5.1; 5.2 (cone
instance of GM §5); 5.4; the matrix-entry form of 5.5 with the PSD sign and the rank criterion; the
identification in 5.6 of the compact average with Jack at `α = 1/θ`; 6.1; 6.2; 6.3; the matrix forms
of 6.4 (spectral-radius domain), 6.5 (free `Y`) and 6.6 (arbitrary `Y`). Consumes JIT §§1.1a–2.2,
MP §3.1, GM §5, and from A the gamma/beta/Laplace integrals and 2.3 (to lift the eigenvalue
identities of JIT to matrix statements).

**Extend an existing roadmap instead.** The determinant law `Δ(P(x)y) = Δ(x)²Δ(y)` (1.4) fits EJA
§3.1 as one target; the 5.7 box rule is a one-line Check of JIT's `[a]_λ^k`. Both can stay in A/C if
the owners do not take them. Tau Ceti's latest Hermitian Jacobian, Gram-density and Peirce files
are after the pin; per the owner rule the README is silent on post-pin Tau Ceti and these families
stay targets.

**Beyond.** The converse half of 1.4 (Koecher–Vinberg) is EJA §5, not ours. The quaternionic
spectral theorem with `Sp(m)` conjugation and Haar measure on `Sp(m)` (needed for 1.2, 2.3, 5.1 at
`d = 4`) has no owner and no Mathlib support: either state the quaternionic cases through EJA's
frame theory or mark them Beyond in A and C. The general symmetric-cone (abstract EJA) version of
A–C (FK chapters VI–XII) is Beyond a first pass.

**Dependency order.** (main: SD L6, EJA, RM L5, JIT, MP, GM) → A → {B, C}; B and C independent;
C2 after C1. Later sections (7–8 hypergeometric series) consume C.

## Sources present in `References/` per roadmap

- **A**: Faraut–Korányi 1994 (pp. 103–131: polar/triangular decompositions, generalized powers,
  gamma integrals); Muirhead 1982 (ch. 2–3); Mathai 1997 *Jacobians*; Gupta–Nagar 1999;
  Mathai–Provost–Haubold 2022 (complex domain); Herz 1955 (pp. 479–482, Laplace inversion,
  rectangular decomposition); Terras 2016; Gindikin 1964; Chikuse 2003 (frames, 2.5);
  Forrester 2010 (spectral constants, 2.3); Hua 1963.
- **B**: Faraut–Korányi 1994 (pp. 131–137, Riesz integrals, Thm VII.3.1); Gindikin 1975; Mathai 2014
  (Kober, pp. 312–318); Mathai–Haubold 2011; Mathai 2024; Mathai–Haubold 2008.
- **C**: Faraut–Korányi 1994 (pp. 221–244); Gross–Richards 1987 (Thm 4.8 p. 796, Cor. 5.10 p. 802);
  Takemura 1984; Muirhead 1982 (Thms 7.2.5, 7.2.7, 7.2.10, pp. 243, 248, 254); James 1964 (both);
  Constantine 1963; Koev–Edelman 2006 (Jack hooks); Helgason 1984 and Terras 1985/2016 (spherical
  functions on the positive matrices).
