# Ownership survey, GAPS.md §§7–15 (label `7-15`)

Snapshot of 2026-12-12. Roadmaps on main: `upstream/main` = `7f6a4fa75` (2026-12-12 13:15 UTC).
Tau Ceti: roadmap pin `2fd255d` (2026-11-04) and `origin/main` = `f2e4a00f16f` (2026-12-12).
lean-DLMF `DLMF/MatrixArgument/` at `7c949a24`; its 22 direct `sorry`s are the same 22 that
STRUCTURE.md "Admission dependencies" lists for `6f0bc49` (Generalized 4, GeneralizedConfluence 1,
Gaussian 8, Confluent 4, Bessel 4, Zonal 1), so "proved" below means not in that list and not one of
the three trace-sum dependants named there. SFMAT status is FORMALIZATION.md's.

Abbreviations for roadmaps on main: **JIT** JackIntegralTransforms; **RM** RandomMatrices;
**SD** StandardDistributions; **GH** SpecialFunctionsGeneralizedHypergeometric; **HG**
SpecialFunctionsHypergeometric; **CF** SpecialFunctionsConfluent; **BS** SpecialFunctionsBessel;
**LJ** LaguerreJacobi; **MGB** SpecialFunctionsMotionGroupsBessel; **HS**
SpecialFunctionsHigherSpheres; **SF** SymmetricFunctions; **MP** MacdonaldPolynomials;
**AE** AsymptoticExpansions; **OPG** SpecialFunctionsOrthogonalPolynomialsGeneral. "Scalar" = the case m = 1 only. "TC" = Tau Ceti.

Convention match (checked): JIT's multiplicity `k` is SFMAT's θ (JIT Conventions: Jack α = 1/k,
`[a]_λ^k = ∏_j (a − k(j−1))_{λ_j}`, `C_λ` with `Σ_{|λ|=m} C_λ = p₁^m`), so JIT's eigenvalue
identities are the SFMAT ones for the three fields at k = ½, 1, 2 and for every real k > 0.

Roadmaps read in full or by section and found to own **nothing** in §§7–15:
EuclideanJordanAlgebras (Scope: structure theory only, no integration or special functions),
FiniteGelfandPairsAndZonalPolynomials (finite S_2n/H_n zonal = Jack α = 2; §5 input only),
SiegelModularForms, SpecialFunctionsRankOneSymmetricSpaces, RealSemisimpleLieGroups,
StiefelPolarRetraction (optimisation), ExponentialCone, OperatorMonotoneFunctionsAndMatrixMeans,
HorosphericalHomogeneousSpaces. HS Scope (README l. 1146) puts "Stiefel and Grassmann manifolds and
the zonal polynomials of several variables" explicitly Beyond. GH, HG, CF, BS have no matrix
content (grep `matri|several variables|multivariate` on the scope text: none).

Open PRs checked: **#5473** (JIT §2.3, Dunkl–Laplace injectivity, weighted Dunkl L¹ inversion,
Post–Widder; states "they do not assert Hankel inversion"); **#3199** QuadraticFormsAndMultivariate
Tests (Craig, Hotelling T², Gaussian vector vs Wishart; consumes TC Wishart, no latent roots, no
zonal/hypergeometric); **#3508** AE §§5.6–5.9, 6.3–6.5 (multivariate Laplace method and stationary
phase, Hessians, Gaussian integrals; analytic supplier only); **#4351** WilksLambdaAndMANOVA (Wilks'
Λ as a product of independent betas, Mellin transform, MANOVA; det of the matrix-beta ratio only);
**#4367** NoncentralQuadraticFormsAndGeneralizedCochran (scalar noncentral χ²). No other open PR
title or body hit `matrix argument|zonal|Jack|Wishart|latent|Hankel transform|Laguerre` (grep of
open-prs.tsv titles).

## Table

| # | Family | Owners on main (section, extent) | Open PRs | Tau Ceti pin / latest | lean-DLMF | SFMAT anchor |
|---|---|---|---|---|---|---|
| 7.1 | Parameters, cancellation | JIT Conventions define `[a]_λ^k` (ingredient); GH §1.1 scalar | – | – / – | `partitionalShiftedFactorial_ne_zero`, `matrixHypergeometric2F1_self_right` proved (Generalized) | `hypergeometricCoeff_cons_cons` Proved |
| 7.2 | One-argument pFq, linear term | JIT §1.2 `C_λ` normalization and 1F0 (eigenvalue form, ingredient); GH §1.1 scalar | – | – / scalar `deriv_ordinaryHypergeometric_zero` (latest only) | `matrixHypergeometricPFQ`, `_zero`, `_conj` proved; `matrixHypergeometric0F0_eq_expTrace` derived from admitted trace sum; `matrixHypergeometric1F0_eq_det_cpow` admitted | `pfqTerm_one` Proved |
| 7.3 | Two-argument series, orbital average | JIT §1.2 owns the type-A kernel `J_k(z,x)=Σ C_λ(z)C_λ(x)/(|λ|!C_λ(1ⁿ))` = two-argument 0F0 in eigenvalues, every k>0, locally uniform (partly: 0F0 only, no group average, no pFq); RM §5.4 HCIZ = k=1 orbital average (ingredient) | – | – / – | none | `hasIntegral_pfq_sqrtConj` Admitted |
| 7.4 | Convergence | JIT §1.2 locally uniform `J_k` expansion and 1F0 majorant on Σ|w_i|<1 (partly: 0F0, 1F0); GH §1.1 scalar | – | – / scalar `summable_norm_regularizedHGFun` (latest only) | `matrixHypergeometricPFQ_summable_of_le`, `_of_eq_succ`, `not_summable_…_of_eq_succ`, `_of_lt` proved (no sorryAx) | `summable_pfqTerm_norm` Admitted |
| 7.5 | Termination, rank reduction | GH §1.1 scalar terminating series | – | – / scalar `ordinaryHypergeometric_neg_nat_eq_sum` (latest) | `matrixHypergeometricPFQ_eq_sum_of_neg_nat`, `_fin_one` proved | `pfqTerm_diagonal_pad` Admitted |
| 7.6 | Scalar multiples of I | **JIT §1.2 owns** the Jack 1F0 binomial `Σ[a]_λ^k C_λ(w)/|λ|! = Δ(1−w)^(−a)` for Σ|w_i|<1, every a∈ℂ, k>0; w = t·1 is 7.6 (owned in eigenvalue form; matrix packaging only) | – | – / – | `matrixHypergeometric1F0_eq_det_cpow` admitted; `zonalPolynomialAtOne_single` proved | `hasSum_pfqTerm_binomial_smul_one` Derived |
| 8.1 | Laplace recurrence | JIT §2.1a (Jack-Laguerre integral = 6.5 at S=I) and §2.2 (Macdonald's Laplace identity, one Jack against `J_k`) — ingredients, not the pFq recurrence; GH §7.1 scalar (`regularizedGeneralizedHypergeometric_eq_laplace`) | #3508 no | – / – | `hasIntegralOn_matrixHypergeometricPFQ_laplace` proved, signed form (Y = −I) only | `laplace_pfq` Admitted |
| 8.2 | Beta recurrence | JIT §2.1 Kadell Jack-Selberg integral (= 6.6 at Y=I in eigenvalues; ingredient); GH §1.2 Euler integral scalar | – | – / – | `hasIntegralOn_matrixHypergeometricPFQ_euler` admitted | `beta_pfq` Admitted |
| 8.3 | Two-argument Laplace recurrence | JIT §2.2 (Laplace of one Jack against the two-argument kernel; ingredient) | – | – / – | none | `laplace_pfq₂` Admitted |
| 8.4 | Confluence limits | GH §2.1 scalar | – | – / scalar `Hypergeometric/Kummer/Confluence.lean` (latest) | `tendsto_matrixHypergeometricPFQ_snoc`, `_snoc_denom` proved (pointwise) | `tendsto_pfq_cons_upper` Admitted |
| 9.1 | Gauss Euler integral, continuation | HG §1.1–1.2 scalar | – | – / scalar `intervalIntegrable_eulerIntegrand`, `analyticOnNhd_eulerIntegral` (latest) | `hasIntegralOn_matrixHypergeometric2F1` admitted (Gaussian) | `gauss_euler` Admitted |
| 9.2 | Gauss summation | HG §4.2 scalar | – | – / scalar `GaussSummation.lean` (latest) | `matrixHypergeometric2F1_one` admitted | `hasSum_pfqTerm_gauss_one` Admitted |
| 9.3 | Pfaff, Euler | HG §5.1 scalar | – | – / scalar `EulerIntegral/Pfaff.lean`, `EulerTransformation.lean` (latest) | `matrixHypergeometric2F1_pfaff`, `_euler` admitted | `gauss_pfaff` Admitted |
| 9.4 | Terminating (Chu–Vandermonde) | HG §1.3/§4.2 scalar | – | – / scalar `ordinaryHypergeometric_neg_nat_one` (latest) | none matrix | `pfq_gauss_neg_nat_one` Admitted |
| 9.5 | Gauss radial system, uniqueness | HG §3.1 scalar | – | – / scalar `ordinaryHypergeometric_gaussEquation_of_norm_lt_one` (latest) | `matrixHypergeometric2F1_gaussPDE`, `eq_…_of_gaussPDE` admitted | `gauss_system` Admitted |
| 10.1 | Kummer M: Euler integral, Kummer transform | CF §1.1–1.2, §2.1 scalar (Kummer transformation is Mathlib's, CF l. 68) | – | – / scalar `Kummer/EulerIntegral.lean`, `Kummer/Transformation.lean` (latest) | `hasIntegralOn_matrixHypergeometric1F1`, `matrixHypergeometric1F1_kummer` admitted | `kummer_transform` Admitted |
| 10.2 | Confluent radial system | CF §1.3 scalar | – | – / scalar `Kummer/SolutionSpace.lean` (latest) | limit `tendsto_matrixHypergeometricPFQ_snoc` proved; no system | `kummer_system` Admitted |
| 10.3 | Second kind Ψ | CF §1.4, §2.1 scalar (Tricomi U, Laplace integral) | – | – / scalar `Kummer/Tricomi/*` (latest) | `matrixKummerPsi`, `integrableOn_matrixKummerPsi`, `hasIntegralOn_matrixKummerPsi_mellin` proved | `psi_zero` Derived |
| 10.4 | Ψ transformation | CF §1.4 scalar (U Kummer transformation) | – | – / scalar `Kummer/Tricomi/Transformation.lean` (latest) | none | `psi_transform` Admitted |
| 10.5 | Laplace pair M ↔ 2F1 | CF §8.1 scalar | – | – / – | `hasIntegralOn_matrixHypergeometric1F1_laplace` admitted (weight = lower parameter only) | `laplace_kummer` Derived |
| 11.1 | Bessel J, I as 0F1 | BS §2.3 scalar (0F1 forms) | – | – / scalar `Bessel/*` (latest) | `matrixBesselA_eq_matrixHypergeometric0F1` proved | `besselJ_scalar` Admitted |
| 11.2 | Bessel radial system | BS §1.1, §1.3 scalar | – | – / scalar | `tendsto_matrixHypergeometric1F1_matrixBesselA`, `matrixBesselA_zero` proved; no system | `bessel_system` Admitted |
| 11.3 | Laplace characterization | BS §11.2 scalar (Laplace/Weber integrals 10.22.49–51); #5473 supplies type-A Laplace injectivity (uniqueness ingredient, not this identity) | #5473 (ingredient) | – / – | `hasIntegralOn_matrixBesselA_laplace` admitted | `laplace_besselJ` Admitted |
| 11.4 | Sonine integral | BS §11.1 scalar (Sonine's first finite integral); GH §1.2 Euler integral | – | – / – | scalar only | `besselJ_sonine` Derived |
| 11.5 | Stiefel (frame) Fourier integral | HS §4.6 (plane-wave Funk–Hecke multiplier, l = 0) and MGB §5.3/§6.1: one-column real case only | – | – / one column `besselZonal_eq_integral_sphere`, `integral_toSphere_exp_inner` (`Bessel/Zonal/Sphere.lean`, latest) | `integral_expTrace_orthogonal` admitted | `hasIntegral_frame_fourier` Admitted |
| 11.6 | Bessel product formula | MGB §2.2 radial multiplication formula `besselJ_mul_besselJ_eq_integral` (scalar m=1 analogue); BS §4.3 Gegenbauer addition | – | – / scalar `Bessel/PolarAddition.lean` (latest) | none | `bessel_product` Admitted |
| 11.7 | Bessel convolution, hypergroup | none | – | – / – | `hasIntegralOn_matrixBesselA_convolution` admitted (additive Laplace convolution, different operation) | `map_besselSum_assoc` Admitted |
| 11.8 | Bessel K of the cone | BS §5.1 scalar (Schläfli / cosh form of K) | – | – / scalar `Bessel/K/Integral.lean` (latest) | `integrableOn_matrixBesselB`, `matrixBesselB_neg` proved | `besselK_neg` Admitted |
| 11.9 | Two scales, Mellin of K | BS §11.4 scalar (integrals of I, K incl. Mellin) | – | – / – | `tendsto_matrixKummerPsi_matrixBesselB` proved; `hasIntegralOn_matrixBesselA_mul_matrixBesselB` admitted | `mellin_besselK` Admitted |
| 12.1 | Hankel transform on the cone | MGB §5.2 owns the scalar Hankel unitary involution for every real ν > −1 (m = 1) | #5473 (Dunkl L¹ inversion; explicitly not Hankel) | – / scalar `Bessel/Hankel.lean` (latest) | none | `exists_hankel` Admitted |
| 12.2 | Rectangular Fourier transform | MGB §5.3 `fourier_radial` and HS §4.6 Bochner (one-column case) | – | – / one column `fourier_radial` (`Bessel/Zonal/Fourier.lean`, latest) | none | `fourier_gram` Admitted |
| 12.3 | Laguerre polynomials L_κ^b | LJ Layer 1 scalar | – | – / scalar `RingTheory/Polynomial/Laguerre/*` (latest) | `matrixLaguerreL` def (single degree parameter, Basic) | `laguerre_zero` Admitted |
| 12.4 | Laplace image | JIT §2.1a (Jack-Laguerre integral, ingredient); LJ §2.2 scalar moments | – | – / – | none | `laplace_laguerre` Admitted |
| 12.5 | Orthogonality, invariant basis | LJ §§2.3–2.4 scalar orthogonality and Hilbert bases | – | – / scalar `Analysis/SpecialFunctions/Laguerre/*` (latest) | none | `laguerre_orthogonal` Admitted |
| 12.6 | Hankel eigenfunctions | MGB §5.2 `hankelTransform_laguerre` + basis (scalar) | – | – / – | none | `hankel_laguerre` Admitted |
| 12.7 | Rectangular partitions | none (TC Schur full columns ingredient) | – | `diagramSchurPoly_eq_prod_X_pow_mul_of_rowLen_eq_add` at pin and latest | `matrixLaguerreL` (gamma-ratio side) | `laguerre_rectangle` Admitted |
| 13.1 | Schur polynomials, C_κ = |κ|! s_κ/H_κ | **Mostly owned**: SF §3.2 hook-content (s_λ at 1ⁿ via q → 1); JIT §1.1a Jack evaluation at α=1 and §1.2 `u_λ = m!/∏(a+1+k l)` (= |λ|!/H_λ at k=1); MP §2.3/§3.2 Schur = Jack α=1 | – | `schurPoly_mul_alternant`, `diagramSchurPoly_mul_alternant`, `eval_one_schurPoly_eq_card_boundedSSYT`, `weylDimension_weightOfShape_eq_prod_div` at pin | none | `exists_continuous_schurQuotient_one` Admitted |
| 13.2 | Determinant of scalar pFq (Gross–Richards) | none | – | – / `ConfluentVandermonde.lean` (latest only) | none | `hasSum_unitaryTerm` Admitted |
| 13.3 | HCIZ | **RM §5.4 owns** HCIZ with c_n = ∏ j!, continuous extension at collisions and t = 0, and n = 2 checks; the identification with two-argument 0F0 is not owned (JIT §1.2 at k=1 gives the series side) | – | – / – | none | `hasIntegral_exp_trace_unitary` Admitted |
| 13.4 | Andréief identity | **RM §8.2 owns** (AGZ Lemma 3.2.3); OPG Scope defers to RM §8.2 | – | – / **`integral_det_mul_det`, `integrable_det_mul_det` in `MeasureTheory/Integral/Determinant/Andreief.lean` (latest, 2026-11-19)** | none | `integral_det_mul_det` Admitted |
| 14.1 | Gamma / Wishart law, Laplace transform | **SD §6.3–6.4 owns real field**: `nonsingularWishartMeasure` (real degree, density), `wishartGramMeasure` (incl. singular), cone Laplace `det(1+2ΘS)^(−n/2)`; complex/quaternion and Riesz-measure identification not owned | #3199, #4351 consume | `wishartGramMeasure_eq_nonsingularWishartMeasure`, `integral_exp_neg_trace_mul_{wishartGram,nonsingularWishart}Measure` at pin | none | `gammaDensity_laplace` Admitted |
| 14.2 | Zonal moments, det moments | SD §6.4 (mean, covariance) and §6.5 (`integral_rpow_det_nonsingularWishartMeasure`, real q, sharp threshold): partly; zonal moments not owned | – | `integral_id_…`, `integral_rpow_det_…` at pin | `hasIntegralOn_zonalPolynomial_laplace` proved (6.5 ingredient) | `gammaDensity_zonal` Admitted |
| 14.3 | Noncentral Wishart | SD §10.5 scalar noncentral χ² only | #4367 (scalar) | `map_norm_sq_multivariateGaussian_noncentral`, `mgf_id_noncentralChiSquaredMeasure` at pin (scalar) | none | `noncentral_laplace` Admitted |
| 14.4 | Matrix beta, independence | SD §6.4 convolution `W(n₁)∗W(n₂)=W(n₁+n₂)` (sum law); RM §5.3 Jacobi eigenvalue laws of `(A+B)^(−1/2)A(A+B)^(−1/2)` for β=1,2, natural degrees (eigenvalues only): partly | #4351 (det of the ratio = beta product) | `nonsingularWishartMeasure_conv_…`, `map_div_add_prod_gammaMeasure`, `indepFun_div_add_gammaMeasure`, `map_div_gammaMeasure` at pin (scalar beta–gamma) | none | `gamma_beta_independent` Admitted |
| 14.5 | Joint eigenvalue density | RM §5.3 owns Laguerre/Jacobi eigenvalue laws for β = 1, 2 with Gamma-product normalizations (C = I), and Laguerre β-densities for every β>0 by bidiagonal models: partly; general scale C (0F0 factor) not owned | – | `map_symmetricFinOneEquiv_nonsingularWishartMeasure` at pin (size one) | none | `gamma_spectrum` Admitted |
| 14.6 | Largest root / interval probability | none | – | – / – | none | `gammaDensity_interval` Admitted |
| 14.7 | Frame and projection normalizers | HS §4.6 one-column ingredient | – | – / one column (latest, as 11.5) | none | `projection_normalizer` Admitted |
| 15.1 | Weight truncation, box update | GH §1.1 scalar coefficients | – | – / scalar `ordinaryHypergeometricCoefficient_add_one` (latest) | `matrixHypergeometricPFQ_eq_sum_of_neg_nat` proved (exact terminating truncation) | `hypergeometricCoeff_update_succ` Proved |
| 15.2 | Jack branching, Koev–Edelman | MP §2.2 skew/branching identities (q,t, no closed coefficient; Jack by §3.2 degeneration) and JIT §2.1 Okounkov–Olshanski interlacing integral: ingredients; closed Jack branching coefficients and the algorithm not owned | – | `diagramSchurPoly_eq_sum_interlacingShapes` at pin (α=1) | none | `exists_zonal_branching` Admitted |
| 15.3 | Kummer truncation bound | none | – | – / – | none | `exists_kummer_tail_bound` Admitted |
| 15.4 | Large positive argument of M | CF §5.2 scalar | – | – / – | none | `isEquivalent_kummer_neg` Admitted |
| 15.5 | Ψ asymptotic expansion | CF §5.1 scalar; AE §§3.3, 4.2 Watson's lemma (supplier) | #3508 (multivariate Laplace, supplier) | – / – | none | `isBigO_psi_remainder` Admitted |
| 15.6 | Butler–Wood Laplace approximation | none (#3508 AE §§5.6–5.9 multivariate Laplace method is the analytic background, not this formula) | #3508 (background) | – / – | none | `existsUnique_saddle_root` Proved |

Tau Ceti pin note: at `2fd255d` there is no `Analysis/SpecialFunctions/Hypergeometric`, `…/Bessel`,
`…/Laguerre` directory (0 files each; 55, 23 and 9 files at latest). Every scalar Tau Ceti name in
GAPS §§7–12, 15 (`deriv_ordinaryHypergeometric_zero`, `summable_norm_regularizedHGFun`,
`ordinaryHypergeometric_neg_nat_eq_sum`, `…_neg_nat_one`, `…_gaussEquation_of_norm_lt_one`,
`intervalIntegrable_eulerIntegrand`, `analyticOnNhd_eulerIntegral`,
`ordinaryHypergeometricCoefficient_add_one`) exists only after the pin (verified by `git grep` of
the declaration at both commits). The Wishart, multivariate-Gamma, gamma–beta and Schur names of
§§13–15 exist at the pin. `ConfluentVandermonde`, Andréief and the zonal Bessel files are post-pin.

## Split proposal

Families owned on main are consumed, not restated: 7.6 (JIT §1.2), 13.3 (RM §5.4), 13.4 (RM §8.2),
13.1 value (SF §3.2 + JIT §§1.1a, 1.2), real-field 14.1 and the det/mean parts of 14.2 (SD §§6.3–6.5),
C = I parts of 14.5 (RM §5.3), and every m = 1 case (GH, HG, CF, BS, LJ, MGB, HS sections in the
table). §13 is too thin after this to stand alone.

1. **R7 MatrixHypergeometricSeries** (≈ 25 headlines): 7.1–7.5, the matrix packaging of 7.6
   (consuming JIT §1.2), 8.1–8.4, 15.1, 9.4 (terminating, finite sums only), and the complex-field
   specializations 13.1 (adapter only), 13.2 and the series side of 13.3 (`0F0(;;X,Y)` = RM §5.4's
   integral). Needs the §§5–6 zonal roadmap (6.2, 6.4–6.6) and the §§3–4 cone-integral roadmap.
2. **R9 GaussAndConfluentFunctionsOfMatrixArgument** (≈ 25–30): 9.1–9.3, 9.5, 10.1–10.5, 15.3–15.6.
   Needs R7 (8.1, 8.2, 8.4) and 3.2–3.3, 4.3. The two radial systems 9.5/10.2 with uniqueness are
   the L-size core; 15.6 (Butler–Wood) is a small computational tail that may consume #3508 if it
   merges.
3. **R11 BesselFunctionsOfMatrixArgumentAndHankelTransforms** (≈ 30): 11.1–11.5, 11.8–11.9,
   12.1–12.7. Needs R7 (8.2, 8.4), R9 (10.2 for 11.2, 10.1 for 12.7), 2.5 (Stiefel), 4.1–4.3
   (Laplace uniqueness; #5473's Dunkl–Laplace injectivity is a type-A eigenvalue analogue, usable
   only if merged and only for symmetric inputs). MGB §5.2 / LJ supply the m = 1 checks.
4. **R14 MatrixVariateDistributionsAndLatentRoots** (≈ 20–25): 14.1 beyond SD (complex and
   quaternionic fields, Riesz-measure identification, transform via 4.3), 14.2 zonal moments,
   14.3, 14.4 (independence, both beta kinds), 14.5 for general C, 14.6, 14.7. Consumes SD Layer 6,
   RM §§5.3–5.4, 8.2; needs R7 (7.3), R9 (10.1 for 14.6), R11 (11.3 modified kernel for 14.3, 11.5
   for 14.7). #4351 (Wilks) is a sibling consumer, not an owner.
5. **Beyond** (separate later roadmap or out of scope): 11.6–11.7 Rösler Bessel product formula and
   matrix Bessel hypergroup (needs matrix-ball measure, overlap densities of two Stiefel frames,
   bounded holomorphic uniqueness in the index; no hypergroup foundations on main).
6. **To the §§5–6 polynomial roadmap or an MP/JIT extension**: 15.2 (closed Jack branching
   coefficients, Koev–Edelman evaluation). Its natural home is with the Jack basis (MP §§2.2, 3),
   not with the series.

Dependency order: §§1–6 roadmaps → R7 → {R9, R11 (R11 after R9 for 11.2, 12.7)} → R14 → (Beyond
11.6–11.7 after R11).

## Sources (PDFs present in `References/`) per proposed roadmap

- **R7:** Muirhead 1982 (ch. 7, pp. 258–261, Thm 7.3.3 p. 260); Gross–Richards 1987 (Thm 6.3
  p. 804, Cor. 5.10 p. 802); Faraut–Korányi 1994 (pp. 318–320); James 1964 (both papers);
  Constantine 1963; Takemura 1984; Koev–Edelman 2006 (15.1). Complex-field part: Forrester 2010
  (Prop. 11.6.1 p. 532, consumed via RM).
- **R9:** Faraut–Korányi 1994 (pp. 329–331, Thm XV.3.13 p. 340); Muirhead 1982 (Thms 7.5.5, 7.5.6,
  pp. 274, 277); Herz 1955; Butler–Wood 2002 (pp. 1161–1164), Butler–Wood 2003; Mathai 1997.
- **R11:** Herz 1955; Faraut–Korányi 1994 (pp. 320–329, Thm XV.4.1 p. 341, Prop. XV.4.2 and
  Cor. XV.4.3 pp. 344–345, pp. 355–356); Muirhead 1982 (pp. 281–285); Terras 1985 and 2016;
  Chikuse 2003; Butler–Wood 2003.
- **R14:** Muirhead 1982 (chs. 3, 9, 10; Thm 10.3.2 p. 442); James 1964 (both); Constantine 1963;
  Gupta–Nagar 1999; Chikuse 2003; Mathai–Provost–Haubold 2022; Forrester 2010.
- **Beyond 11.6–11.7:** Rösler 2007 (Thm 3.6 p. 762, Thms 3.10, 3.12 pp. 765, 767, Cors. 4.6–4.7
  p. 776).
- **15.2:** Koev–Edelman 2006 (Algs 4.1–4.2 pp. 839–840); Takemura 1984.

Locators are those of SYNOPSIS.md "Reference guide"; they were not re-read in the PDFs for this
survey.
