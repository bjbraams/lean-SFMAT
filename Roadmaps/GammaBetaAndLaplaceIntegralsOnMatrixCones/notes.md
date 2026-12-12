# Notes: GammaBetaAndLaplaceIntegralsOnMatrixCones

Working notes for roadmap 1 of the SFMAT plan. Not a submission file.

## Decisions

- One carrier for both fields: `selfAdjoint.submodule ℝ (Matrix (Fin m) (Fin m) 𝕜)` with
  `[RCLike 𝕜]`, the carrier of Tau Ceti's `TauCeti.SelfAdjointMatrix` scope. Under `import Mathlib`
  `volume` did not elaborate on the generic carrier (finite-dimensionality not found), so the file
  adds `hermFiniteDimensional := FiniteDimensional.finiteDimensional_submodule _`; with it the
  Tau Ceti volume comparisons apply and `coordVolume_real`, `coordVolume_complex` are proved.
- Measure: coordinate Lebesgue (`coordVolume = 2^(−(n−m)/2) · volume`), as in Muirhead,
  Gupta–Nagar, Mathai–Provost–Haubold and Tau Ceti's symmetricLebesgue / hermitianLebesgue. Faraut–
  Korányi's trace-form gamma is `2^((n−m)/2)` times ours; stated as a negative control.
- Lower triangular `T` coded by a self-adjoint `A` (`lowerPart`), so `dT` is again `coordVolume`;
  this avoids a second measure on triangular matrices.
- `vectorPower` through real logs of leading minors (junk off the cone, stated). Constant-exponent
  telescoping to `detPow` is a Check, not a theorem (closes by a Fin telescoping argument only).
- `coneGammaVec` defined as the product formula (entire/meromorphic, no continuation needed); the
  integral is the theorem.
- `coneGamma_add_one` needs `a ≠ θj` (Mathlib `Γ(0) = 0` junk); hypothesis added.
- Spectral change of variables: owned by RandomMatrices §5.2 (and Tau Ceti's
  `exists_lintegral_selfAdjoint_spectral` with ∃c). The value of the constant for `coordVolume`
  is owned here and stated as `lintegral_coordVolume_spectral` (pre-review 1, C14).
- `analyticOnNhd_tubeLogDet`: the conjunct "equals real log at T = 0" dropped (holds by
  definition, no hypothesis); now a Check.
- Determinant law: EuclideanJordanAlgebras has no `det` declaration name; the law is read off
  frames (`det_quadratic_frame`), and `Det P(x)` is raised to the rank to avoid division.
- Names vs SYNOPSIS/GAPS: `power_lower_congr` → `vectorPower_selfAdjointConjugate_lowerPart`;
  `det_quadraticRep` → `det_quadratic_frame`.
- Two Tau Ceti names (`Matrix.det_symmetricCongruenceLinearMap`,
  `Matrix.isOpen_setOfPred_posDef_selfAdjoint`) are in modules not imported; cited by file path in
  prose rather than importing them only for `#check`.

## Ownership check

- StandardDistributions §6.1 (real carrier, symmetricLebesgue, real congruence), §6.2 (real
  Cholesky Jacobian), §6.3 (real multivariate gamma integral, divergence), §6.6 (real inversion):
  consumed; here only the `𝕜`-generic statements.
- RandomMatrices §5.1 (complex coordinate measure), §5.2 (spectral change of variables β = 1, 2):
  consumed.
- SpecialFunctionsGamma §10.3: Mehta's integral (with `TauCeti.integral_selberg_hermite` named
  there; not at our pin's import set, used only in prose).
- EuclideanJordanAlgebras §§1.2, 2.1, 2.3, 2.4, 3.1, 6.1, 6.2: definitions copied verbatim,
  structure theorems consumed. The determinant law `det(P(x)y) = det(x)² det(y)` is not stated
  there (checked §§2.4, 3.1, 6.x).
- JackIntegralTransforms §§1.2a, 2.1a, 2.2: eigenvalue forms; not consumed.
- Open PRs (prose only, none consumed, so no depends-on block): #5473 (JIT §2.3, radial Laplace
  inversion), #4351 WilksLambdaAndMANOVA (scalar matrix integrals), #3470
  FractionalCalculusAndMittagLeffler (scalar Riemann–Liouville).
- Tau Ceti at f98bd9c: symmetricLebesgue, hermitianLebesgue, volume comparisons,
  selfAdjointConjugate + det lemmas, complex congruence lintegral, symmetric inversion,
  exists_lintegral_selfAdjoint_spectral, UnitaryGroup.selfAdjointConj, haarProb,
  multivariateGamma. No complex Cholesky, complex inversion, Selberg/Mehta-with-constant for
  matrices.
- Tau Ceti after the pin (origin/main, 4282 commits): nothing relevant found in
  HermitianMatrix/SymmetricMatrix/SelfAdjointMatrix/MultivariateGamma (only SkewHermitian,
  RepresentationCount and small edits); no complex Wishart, Hermitian inversion or Cholesky.

## Locator audit (printed pages; offsets from PDF index)

- Faraut–Korányi (printed = PDF − 10): Prop III.4.2(i) p.52; Thm VI.3.9, Prop VI.3.10 p.114;
  Thm VII.1.1 p.123; Prop VII.1.2 p.124; Cor VII.1.3 pp.124–125; Thm VII.1.7 p.130.
- Muirhead (printed = PDF − 26): Thm 2.1.6 p.58; 2.1.8 p.59; 2.1.9 p.60; Def 2.1.10 and
  Thm 2.1.11 p.61; 2.1.14 p.66; 2.1.15 p.70; Thm 3.2.17 p.104.
- Gupta–Nagar (printed = PDF − 15): Def 1.4.1, (1.4.3), (1.4.4) p.18; Thm 1.4.1, (1.4.6) p.19;
  Thm 1.4.2, (1.4.9) p.20; Def 1.4.4, Thm 1.4.3 p.21.
- Herz 1955 (journal pages): §1 p.478; tube, Laplace, inversion p.479; (1.1) p.479–480,
  convolution p.480; Lemma 1.4 p.482.
- Mathai–Provost–Haubold 2022 (printed = PDF − 26): §1.6 from p.39; Thms 1.6.5, 1.6a.5 p.44;
  1.6.6, 1.6a.6 p.45; 1.6.7, 1.6a.7 p.47; (5.1a.1)–(5.1a.3) pp.291–292; (5.3a.1)–(5.3a.5) p.305.
- Gindikin 1964 (journal pagination of the translation): Thm 2.1 p.22; (2.30) p.24; Def 2.4 p.24.
- Terras 2016: Prop 1.2.1 p.45; Exercise 1.2.2 p.46; (1.45), Exercises 1.2.3–1.2.4 p.47;
  Prop 1.2.3 p.49.
- Chikuse 2003: Lemma 1.5.1 p.19; Lemma 1.5.2 p.20.
- Not cited: Hua 1963, Forrester 2010 (not verified for these statements); Mathai 1997 is a scan
  without a text layer.
- Misprints found: none.

## Numerical checks (scripts and outputs in notes/)

- `checks_jacobians.py/.out`: congruence `|det g|^(2h)`, inversion `Δ^(−2h)`, triangular Jacobian
  by finite differences at m = 1, 2, 3, both fields; negative controls (real exponents over ℂ:
  18.27 vs 28.87 at m = 2; upper triangular multiplicativity fails); det law; spectra swap;
  log-coordinate identity. All pass.
- `checks_tube.py/.out`: `exp(tubeLogDet) = det` for m ≤ 4, both fields; continuity along a path
  where the principal log jumps by 2π (negative control); complex-tube Laplace at m = 2 (real)
  to 10 digits; Jacobi complementary minors; inversion constant `2^(n−m)/(2π)^n` on a Gaussian.
- `checks_constants.py/.out` (mpmath, 50 digits): spectralConstant vs Muirhead/MPH constants for
  m ≤ 5; Gaussian vs Mehta; unordered-chamber negative control; FK/coord gamma ratio √2 and 2.
- `checks_integrals.py` with partial output `checks_integrals_part1.out` (3.1 vector gamma m = 2
  both fields with FK negative control, multivariateGamma identification, recurrence: all pass);
  the rest of that script (nquad in 3–4 dimensions) was too slow and was stopped.
- `checks_integrals2.py/.out` (vectorized Gauss–Laguerre/Jacobi/Legendre and Monte Carlo): 4.3 at
  nondiagonal S, both fields, 10 digits, negative control Δ_(−s)(S) differs (1.658 vs 1.811,
  4.510 vs 5.210); 3.2 scalar both fields (7–8 digits), vector p = (2.7, 1.9), q = (2.9, 2.2)
  (7 digits), scaled vector and scalar at X0 = [[2, 1/2], [1/2, 1]] (6–8 digits); 3.3 both fields
  (8 digits); 3.4 m = 1 (k = 2) dblquad 0.0210903605 both sides; 3.4 m = 2 real Monte Carlo with
  8·10⁶ samples 7.2815e−6 ± 6.8e−8 vs 7.3035e−6 (z = −3.2, superseded below); 2.4 tr X⁴ test
  3.44777 vs 3.44748 (real; the chamber quadrature lost digits at the kink, superseded below)
  and 3.4894321 both sides (complex); polar moments (README 3.5) within 1.4 standard errors at
  (l, m) = (1, 1), (2, 2), (3, 2), both fields.
- `checks_rerun1.py/.out` (pre-review 1): 2.4 both sides 3.4477707351 (real) and 3.4894320998
  (complex), chamber integral by dblquad on x₂ < x₁; 3.4 Monte Carlo with 2·10⁸ samples
  7.297066e−6 ± 9.7e−9 vs exact 7.3035146e−6 (z = −0.67).
- `checks_named.py/.out` (pre-review 1, C07): the named points used in the README Checks of 1.1,
  1.3, 2.2, 2.3, 2.5 and 4.1.
- Original plan for `checks_integrals.py`: 3.1 vector gamma m = 2 (both fields, FK negative
  control); identification with multivariateGamma; recurrence; 4.3 at nondiagonal S (both fields,
  with `Δ_(−s)(S)` negative control); 3.2 scalar (both fields), vector, scaled scalar and vector
  scaled; 3.3 (both fields); 3.4 m = 1 quadrature and m = 2 Monte Carlo; 2.4 constant with `tr X⁴`;
  2.6 polar Monte Carlo moments. See the output file for which ran to completion.

## Doubts

- `lintegral_rect_polar` uses `volume` on `Fin l → Fin m → 𝕜`; for `𝕜 = ℂ` this is Lebesgue in
  real and imaginary parts (Mathlib's `Complex.volume_preserving_equiv_real_prod`), as the
  constant assumes.
- `ae_eq_of_laplace_eq` is cited to Gupta–Nagar's uniqueness remark after Def 1.4.1 (real); the
  route goes through inversion/Fourier uniqueness.
- `laplace_inversion` asks continuity of `f` at `X` and integrability of the slice; weaker forms
  (a.e. inversion in L²) are left out.

## Pre-review 1 responses

- F01 fixed: 2.2 consumes Tau Ceti `MeasureTheory.lintegral_comp_selfAdjointConjugate` (ℂ) and
  StandardDistributions §6.1 `map_symmetricCongruence_symmetricLebesgue` (ℝ); the Lean headline is
  kept as the `RCLike`/`coordVolume` packaging and the ownership sentence is narrowed. Jacobian and
  SymmetricMatrix.Congruence are imported (consumed in the proof route). Real cases credited in 1.3
  (StandardDistributions §6.2) and 4.3 (§6.3).
- F02 fixed: polar coordinates moved to §3.5 (Lean tag §3.5, theorem moved after the Dirichlet
  integral); the Needs remark removed; How to read the build, Downstream, Scope updated.
- F03 fixed: 4.1 uniqueness via the one-variable strip argument
  (`AnalyticOnNhd.eqOn_of_preconnected_of_frequently_eq`, `Convex.isPreconnected`) and
  `MeasureTheory.Measure.ext_of_charFun` on positive/negative parts of Re and Im of the damped
  difference; 4.3 tube step likewise. All names checked at Mathlib 9a422c5 by `#check`.
- C01 fixed (FK locators marked "at real points"; FK removed from the tube-holomorphy bullet).
- C02 fixed (sufficiency only; Gindikin Theorem 2.2, (2.35), pp. 24–25 verified).
- C03 fixed (Muirhead Theorem A9.7, p. 592 verified; Theorem 2.1.9 kept for 2.3).
- C04 fixed (README statements use `etr X`; Conventions note Muirhead's `etr(−X)`).
- C05 fixed (recomputed: 3.4477707 both sides over ℝ).
- C06 fixed (2·10⁸-sample run, exact value stated).
- C07 fixed (named points, `checks_named.py`).
- C08 fixed: the lemma is removed from Suggested.lean (no section used it) and kept as a prose
  remark citing `MvPolynomial.funext_set`; 1.2 dropped from 4.1's Needs.
- C09 fixed (consequences moved to a sentence without a Lean name).
- C10 fixed (PR named by title, verified through the GitHub API, no status word).
- C11 fixed (Summary: vector beta of the first kind, scalar second kind; generalized powers at real
  points, scalar powers on the tube).
- C12 fixed (GramDensity file and StandardDistributions §6.4 named as special cases of 3.5;
  "frame quotients" phrase removed). The two GramDensity declarations are cited by file path, not
  by name, to avoid importing that module only for `#check`.
- C13 fixed (lean-SFMAT `existsUnique_lowerTriangular` verified sorry-free; four targets).
- C14 fixed (`lintegral_coordVolume_spectral` added).
- N01 fixed. N02 fixed in body.md (31 headlines, 32 Lean statements). N03 fixed: Checks added for
  `Damped`, `toComplex`, `complexify`/`tubeCoords`, `frameEmbedding`, `coneSimplex`, `invMeasure`,
  each with a negative control. N04 fixed: README title uses the family form of body.md.
- Question 1 (owner's ruling): unfiled siblings are described by content in the README; body.md
  keeps names.
- Question 2 (decided here): keep the single `lintegral_posCone_comp_hermInv` for both fields. Its
  real case is consumed from StandardDistributions §6.6 inside the route, and the complex case is
  the new content; a ℂ-only statement would split a statement that downstream roadmaps use
  uniformly in `𝕜` and would add a second name for the same fact without a new hypothesis.
