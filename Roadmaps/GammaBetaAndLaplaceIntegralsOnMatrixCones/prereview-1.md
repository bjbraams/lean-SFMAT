# Pre-review 1: GammaBetaAndLaplaceIntegralsOnMatrixCones

**Verdict: CHANGES NEEDED**

## Summary

`Suggested.lean` compiles at the pins (Lean 4.37.0-rc1, Mathlib `9a422c5`, Tau Ceti `f98bd9c`)
with 27 `sorry` warnings and no other warnings. None of the 32 statements is false at the small
cases I tried: m = 0, 1, 2, both fields, k = 0 for the Dirichlet integral, and the boundary of the
gamma region. The verbatim copies of the EuclideanJordanAlgebras definitions match main.

Three findings need changes before filing:
- an ownership duplicate with pinned Tau Ceti (the complex congruence Jacobian);
- a layer-level dependency cycle (2.6 needs 3.1);
- a uniqueness route whose two key steps have no tool at the needed generality.

The remaining items are locator precision, two Check numbers that are not what the README says,
notation, and bookkeeping.

## Findings

### F01 (P2): the complex congruence Jacobian is in Tau Ceti at the pin; 2.2 owns it again and does not cite it

**Evidence.**
- Tau Ceti `f98bd9c` has `MeasureTheory.lintegral_comp_selfAdjointConjugate`, in
  `TauCeti/MeasureTheory/Measure/HermitianMatrix/Jacobian.lean:70`. For every additive Haar measure
  `μ` on `selfAdjoint.submodule ℝ (Matrix (Fin p) (Fin p) ℂ)` and `C.det ≠ 0`, it states
  `∫⁻ T, g (selfAdjointConjugate ℝ C T) ∂μ = ofReal ((‖C.det‖ ^ (2 * p))⁻¹) * ∫⁻ T, g T ∂μ`. The
  same file has the companion
  `MeasureTheory.lintegral_eq_enorm_det_pow_mul_lintegral_comp_selfAdjointConjugate_conjTranspose`
  (line 86).
- That is exactly the `𝕜 = ℂ` case of `lintegral_comp_selfAdjointConjugate_coordVolume`
  (README 2.2, `Suggested.lean:343`), since `coordVolume ℂ m` is a positive multiple of the
  Haar measure `volume`.
- The `𝕜 = ℝ` case is StandardDistributions §6.1
  (`Matrix.GeneralLinearGroup.map_symmetricCongruence_symmetricLebesgue`).
- Yet the README:
  - writes the route of 2.2 from Mathlib's `map_linearMap_addHaar_eq_smul_addHaar`;
  - claims "the congruence and inversion Jacobians for `RCLike` fields" as owned
    (*Scope and ownership*, second paragraph);
  - leaves `HermitianMatrix/Jacobian.lean` out of *From Tau Ceti*.
- notes.md lists "complex congruence lintegral" as present at the pin, but the README is silent
  on it.

**Fix.**
- Consume both cases. Name `MeasureTheory.lintegral_comp_selfAdjointConjugate` in the route, the
  `*Needs:*` line and *From Tau Ceti*. Import `TauCeti.MeasureTheory.Measure.HermitianMatrix.Jacobian`
  in `Suggested.lean`; the statement uses it, so the import is not there only for a `#check`.
- Narrow the ownership sentence. What remains owned in 2.2 is:
  - the `RCLike` packaging for `coordVolume`;
  - inversion over `ℂ`, which is not at the pin;
  - the invariance of `d_*X`.
- Alternatively, make the congruence bullet prose, with the two pinned results as its two cases,
  and keep `map_invMeasure` as the Lean headline.
- While there, credit the real cases elsewhere too:
  - say "over `ℝ` this is StandardDistributions §6.2" in 1.3: `existsUnique_lowerGram` is
    `TauCeti.cholesky_mul_transpose` plus `TauCeti.eq_cholesky_of_mul_transpose_self_eq` at
    `𝕜 = ℝ`;
  - say the same in 4.3 for `laplace_detPow` at `T = 0`, real `a`: this is the §6.3 companion
    `Matrix.PosDef.integral_det_rpow_mul_exp_neg_trace_inv_mul`, up to the scale `2^(pa)`.

### F02 (P2): Layer 2 needs Layer 3, and Layer 3 needs Layer 2; "How to read the build" says the opposite

**Evidence.**
- 2.6's `*Needs:*` line reads "2.2, 3.1 (with `s = lθ`; 3.1 does not use 2.6)". Its route fixes
  the constant from 3.1.
- 3.1's `*Needs:*` line is "1.3, 2.3; …".
- So there is no cycle between sections, but there is one between layers: Layer 2 needs Layer 3
  (2.6 → 3.1), and Layer 3 needs Layer 2 (3.1 → 2.3).
- *How to read the build* nevertheless states: "The layers are in build order: each layer needs
  only earlier layers and the suppliers." That sentence is false as written.
- ROADMAP-LESSONS ("No layer-level dependency cycles; if a target needs a later one, move it")
  and the README rules on cycles both apply.
- The `*Needs:*` line also carries a remark ("3.1 does not use 2.6"), which tooling reads as a
  need.

**Fix.** Move polar coordinates to the end of Layer 3, as a new §3.5 or a later section. Its only
consumers are downstream siblings, so nothing inside the roadmap moves with it. Then delete the
parenthetical from its `*Needs:*` line, and adjust *Downstream consumers* ("2.6") and *How to read
the build*.

### F03 (P2): the uniqueness route (4.1) and the tube step of 4.3 rest on steps nobody supplies at the needed generality

**Evidence.**
1. The route says the two transforms "agree on the real cone, which is a totally real submanifold
   of maximal dimension, so they agree on the tube". Mathlib's identity theorems
   (`AnalyticOnNhd.eqOn_of_preconnected_of_eventuallyEq` and relatives) need agreement on an open
   set or near a point of the complex domain, not on a totally real slice. No owner is named for
   this step. 4.3 uses the same step for `laplace_detPow`: "agree on the real cone … so they agree
   on the tube".
2. The route then invokes "Fourier uniqueness". The only Fourier tool named for it, in `*Needs:*`
   and in *From Mathlib*, is `MeasureTheory.Integrable.fourierInv_fourier_eq`. That lemma is
   pointwise inversion, and it needs the Fourier transform to be integrable and `f` to be
   continuous at the point. Neither is a hypothesis of `ae_eq_of_laplace_eq`, which assumes only
   `Damped f S` and `Damped g S` for all `S > 0`. ROADMAP-LESSONS: "Never credit an owner that
   does not state the step at the needed generality."

**Fix.**
- For step 1, give the one-variable reduction. For fixed `S > 0` and `T`, the map
  `w ↦ 𝓛f(S + wT)` is analytic on the strip `{w : S + (Re w) T > 0}` (by
  `analyticOnNhd_laplace` composed with an affine map). The strip is convex, hence preconnected,
  and it contains a real interval around `0` on which the two transforms agree. Mathlib's
  `AnalyticOnNhd.eqOn_of_preconnected_of_frequently_eq` then gives agreement at `w = i`. Write the
  same in 4.3.
- For step 2, cite `MeasureTheory.Measure.ext_of_charFun` (finite measures with equal
  characteristic functions are equal). Let `h = e^(−tr(S·))(f − g)`, which is integrable. Its
  Fourier transform vanishes, and so does that of `conj h`; hence the transforms of `Re h` and
  `Im h` vanish. Apply `ext_of_charFun` to the positive and negative parts of each, as
  finite-measure densities. Add the lemma to *From Mathlib* and the 4.1 `*Needs:*` line, with a
  `#check`.

## Small corrections

- **C01. Faraut–Korányi locators claim the tube where the source is on the real cone.**
  - `analyticOnNhd_tubeLogDet` cites "Faraut–Korányi, §VII.1, Proposition VII.1.2, p. 124, where
    `Δ(z)^(−s)` on the tube is introduced". Proposition VII.1.2 (p. 124, PDF 134) is stated for
    `y ∈ Ω`, and §VII.1 does not leave the real cone. Tube domains are FK Chapter IX (from p. 162).
  - `laplace_detPow` cites FK Corollary VII.1.3, pp. 124–125. Part (ii) on p. 125 is again for
    `y ∈ Ω` only.
  - Fix: say "real points" for both FK locators. Keep Gupta–Nagar (1.4.6) p. 19 and Herz (1.1)
    p. 479, which do treat complex `Z` with `Re Z > 0`. Muirhead Thm 2.1.11 p. 61 has
    `Re(Z) > 0` too.
- **C02. Gindikin locators.**
  - Gindikin Theorem 2.1 (p. 22) states only absolute convergence for `Re ρᵢ > …` (sufficiency).
    The README attaches it to the "if and only if" of `integrable_vectorPower_iff` as if it gave
    necessity. Fix: write "for sufficiency" for both FK and Gindikin; necessity is the route's
    Tonelli argument.
  - For the beta value in 3.2, Gindikin Definition 2.4 (p. 24) is the definition. The evaluation is
    Theorem 2.2, (2.35), pp. 24–25.
- **C03. Muirhead Theorem 2.1.9 (p. 60) is the Jacobian of `A = T′T`, not the decomposition.**
  Existence and uniqueness are Theorem A9.7, p. 592 (PDF 618), referred to in the sentence before
  Theorem 2.1.9. Mathai–Provost–Haubold Theorems 1.6.7 and 1.6a.7 (p. 47) are likewise Jacobian
  theorems. Fix: cite Muirhead Theorem A9.7, p. 592 for `existsUnique_lowerGram`, and keep
  Theorem 2.1.9 for 2.3.
- **C04. `etr` notation conflict.**
  - *Conventions* says "`etr X` is `exp(−tr X)`", which matches `Suggested.lean`.
  - But 3.1 writes "`etr(−X) Δ_s(X)` is integrable" and "`∫ etr(−X) Δ_s(X) d_*X`", and the 3.2
    route says "multiply the scaled form by `etr(−X)`". Under the stated convention these read as
    `exp(+tr X)`, a divergent integrand.
  - Fix: write `etr X` in the README statements, or adopt Muirhead's `etr X = exp(tr X)` in
    *Conventions*. The Lean `etr` would then need renaming or a docstring change.
- **C05. 2.4 Check: one of the two numbers is wrong, and they are presented as agreeing.**
  - The README says quadrature of the left side gives `3.44777` over `ℝ`, and `π` times the chamber
    integral gives `3.44748`.
  - Recomputed: `π · ∫_(x₁>x₂) |x₁ − x₂| e^(−x₁⁴−x₂⁴) dx = 3.4477707351`. The left side, computed
    independently in rotated coordinates `(p, q, b)` with polar `(q, b)`, is also `3.4477707351`.
  - Complex: both sides are `3.4894320998`, which agrees with the README.
  - The drafter's chamber quadrature (notes `checks_integrals2.out:16`) lost three digits at the
    kink `x₁ = x₂`. Fix: state `3.4477707` for both sides over `ℝ`. Script and output:
    `prereview-work/checks2.py`, `checks2.out`.
- **C06. 3.4 Check: the recorded Monte Carlo does not support "agrees to the sampling error".**
  - The draft records `7.2815e−6 ± 6.8e−8` against `7.3035e−6` (notes.md, numerical checks). That
    is `z = −3.2`.
  - With `2·10⁸` samples I get `7.30107e−6 ± 9.7e−9` against the exact `7.3035146e−6`
    (`z = −0.25`), so the formula is right.
  - Fix: replace the run in `notes/` and state the exact value with the point.
    `prereview-work/dirichlet_mc.py`, `dirichlet_mc.out`.
- **C07. Checks at unnamed "random" points cannot be reproduced.** ROADMAP-LESSONS asks that a
  sampled Check names its cases. The affected Checks:
  - 1.1, "Random tests confirm …";
  - 1.3, the negative control "at random points the discrepancy is `4.8 · 10⁻³` … `0.15`";
  - 2.2, "Finite-difference Jacobians at random points";
  - 2.3, "`28.867208` … at a random point" and "`18.270854` … at the same point";
  - 2.5, "at random `u`";
  - 4.1, "to `10⁻¹¹` at random `Z`".

  Fix: give the point, for example `t₁₁, t₂₂` and the off-diagonal entry for the 2.3 pair, or
  state the maximum over a named set.
- **C08. 1.2 extension theorem.**
  - The route rebuilds "a polynomial vanishing on a box with nonempty interior is zero, by induction
    … with `Polynomial.eq_zero_of_infinite_isRoot`". That is Mathlib's `MvPolynomial.funext_set`
    (`Mathlib/Algebra/MvPolynomial/Funext.lean:59`, a box with infinite sides).
  - With it, `mvPolynomial_eq_of_eqOn_posCone` is two steps: the cone is open in `b`-coordinates,
    so it contains a box; then apply `funext_set`. No section of this roadmap uses the lemma:
    1.1's polynomial argument is in an abstract EJA, not in `Herm 𝕜 m`.
  - Fix: cite `MvPolynomial.funext_set`, and either prove the lemma in `Suggested.lean` as proved
    API or make it a prose remark. Then drop "1.2" from 4.1's `*Needs:*` line if nothing else
    there uses it.
- **C09. Conclusions attached to Lean-named bullets that are not conjuncts.**
  - `charpoly_sqrtConj_swap`: "In particular `Δ(I − X^(1/2) Y X^(1/2)) = Δ(I − Y^(1/2) X Y^(1/2))`".
  - `exp_tubeLogDet`: "in particular `Δ` has no zero on the tube".
  - `analyticOnNhd_tubeLogDet`: "so it is the holomorphic continuation of the real logarithm".

  Fix: move each to its own sentence without a Lean name. The first could also become a conjunct
  (`(… ).det` of `1 − …`).
- **C10. Status words.** "An open pull request adds a §2.3 to that roadmap" (*Scope and
  ownership*, JackIntegralTransforms bullet). "Open" is a status word, per ROADMAP-LESSONS (COMB
  round). Fix: name the PR by its title in prose, without status: "the pull request *Add
  Dunkl–Laplace injectivity and inversion interfaces* to JackIntegralTransforms (§2.3) …".
- **C11. The Summary overstates two results.**
  - "the transforms of generalized powers" is listed among the tube results, but on the tube only
    scalar powers are stated (`laplace_detPow`). Generalized powers are at real `S` only
    (`integral_exp_pairing_vectorPower`).
  - "the beta integrals of the first and second kinds with vector or scalar exponents": the second
    kind is scalar only.

  Fix: say so.
- **C12. Nearby pinned Tau Ceti material for 2.6 is not named.**
  - Pinned Tau Ceti has:
    - the local complex Gram density `TauCeti.exists_lintegral_hermitianGram_eq` and
      `TauCeti.unitaryGroupVolume` (`HermitianMatrix/GramDensity.lean`: square `l = m`, complex,
      near `I`);
    - the real Gaussian-Gram law (StandardDistributions §6.4).
  - These are ingredients or special cases of 2.6, and *Scope* should say where the boundary is.
  - "Tau Ceti's frame quotients" in 2.6 names no declaration.

  Fix: name the declarations and draw the boundary in one sentence.
- **C13. Prior formalization omits a proved target.**
  - lean-SFMAT `56546ba` `SFMAT/Cone/Geometry.lean:102` `existsUnique_lowerTriangular` proves the
    real case of `existsUnique_lowerGram`. The proof uses Tau Ceti's
    `IsLowerTriangular.eq_of_mul_transpose_self_eq`, and there is no `sorry` in it.
  - README and body.md say "three of the targets".

  Fix: list it and say four.
- **C14. 2.4's constant is statable in Lean at the pins but is left as prose.**
  - The statement has the shape of Tau Ceti's `exists_lintegral_selfAdjoint_spectral`, with
    `coordVolume` and `spectralConstant` in place of `volume` and `∃ c`.
  - 2.5's Lean headline already depends on the value, so a reader cannot see what 2.5 rests on.
  - ROADMAP-LESSONS (COMB upstream round): a named headline that is statable is stated.

  Fix: add `lintegral_coordVolume_spectral` (or similar) and remove the "prose target" sentences in
  2.4, the module docstring and *Conventions* → *Coverage*.

## Format notes

- **N01. Remarks inside `*Needs:*` paragraphs.**
  - 2.6: "(with `s = lθ`; 3.1 does not use 2.6)"; see F02.
  - 2.5: "Mathlib `Real.sinh` and the substitution `x = e^u` by
    `MeasureTheory.lintegral_image_eq_lintegral_abs_det_fderiv_mul`".

  Keep each `*Needs:*` paragraph to names.
- **N02. Headline count in body.md.** "32 headlines carry a Lean name" counts 32 Lean statements
  in 31 headline bullets (`coordVolume_real`, `coordVolume_complex` share one). Say "31 headlines,
  32 Lean statements".
- **N03. Checks for owned definitions.** Several owned definitions have fewer than three Checks or
  no negative control (CLAUDE.local.md rule):
  - `Damped`: none;
  - `toComplex`: none;
  - `complexify` and `tubeCoords`: one;
  - `frameEmbedding`: none;
  - `coneSimplex`: k = 0, 1 only, no negative control;
  - `invMeasure`: one direct Check, plus the 2.2 controls.

  At least `Damped` and `tubeCoords` have natural negative controls, for example a function damped
  at one `S` but not at a smaller one, or a point with `Re` part on the boundary of the cone.
- **N04. Title.** The README title is "Gamma, beta and Laplace integrals on matrix cones". body.md
  line 1 and the family decision use "Special Functions of Matrix Argument: Gamma, Beta and Laplace
  Integrals on Matrix Cones". Choose one form.

## Questions

1. **Unfiled siblings are named in the README.** These names occur in *Downstream consumers* and
   *Scope and ownership*:
   - RieszDistributionsAndFractionalIntegralsOnMatrixCones;
   - ZonalPolynomialsOfMatrixArgument;
   - HypergeometricFunctionsOfMatrixArgument;
   - GaussAndConfluentFunctionsOfMatrixArgument;
   - BesselFunctionsOfMatrixArgumentAndHankelTransforms;
   - MatrixVariateDistributionsAndLatentRoots.

   ROADMAP-LESSONS says never to name roadmaps that are neither on main nor in an open PR, and to
   describe the content instead. The drafting brief (item C) says later siblings appear by name in
   those sections. At filing time none of them exists. The owner should choose: describe by content
   now and add names when they are filed, or keep the names.
2. **Does the 2.2 inversion Jacobian over `ℂ` need its own Lean statement once F01 is applied?**
   It is the one genuinely new Jacobian of 2.2. Alternatively, keep the single
   `lintegral_posCone_comp_hermInv` for both fields, as now.

## Source issues

- No misprints found in the statements checked.
- Locator precision problems: C01 (FK tube), C02 (Gindikin sufficiency only; Definition versus
  Theorem 2.2), C03 (Muirhead Theorem 2.1.9 versus A9.7).
- The README paraphrases throughout. I found no verbatim quotation.

## What was checked

- **Compile.** `lake env lean Suggested.lean` in `/export/scratch1/braams/tauceti-roadmap-main`
  at the pins: 27 `sorry` warnings, no other output (`prereview-work/compile.log`).
  - There are 32 theorems: 27 sorried and 5 proved, the five the README names.
  - Definitions are sorry-free.
  - Every Lean-like code span of the README occurs in `Suggested.lean` (script check).
  - Every Tau Ceti path in the README exists at `f98bd9c`.
  - In `lintegral_rect_polar`, `volume` on `Fin l → Fin m → 𝕜` elaborates through
    `measureSpaceOfInnerProductSpace` / `RCLike.toInnerProductSpaceReal`, which is Lebesgue in the
    real and imaginary parts.
- **Verbatim copies.** `IsCompleteSystem`, `IsPrimitive`, `IsJordanFrame`, `rank`, `quadratic`,
  `IsJordanIdeal` and `IsSimpleJordan` were compared with EuclideanJordanAlgebras `Suggested.lean`
  on main. The bodies are identical; only the docstrings differ.
- **Supplier sections read on main.**
  - EuclideanJordanAlgebras §§2.4, 3.1 (`P(exp(u/2)) = exp(L_u)`), 6.1, 6.2
    (`Tr L_c = dim J / rank J`).
  - StandardDistributions §§6.1, 6.2, 6.3, 6.6.
  - RandomMatrices §§5.1, 5.2.
  - SpecialFunctionsGamma §10.3 (Mehta, with `Γ(1 + c)ⁿ`).
  - JackIntegralTransforms §§1.2a, 2.1a.
- **Ownership by content.**
  - Pinned Tau Ceti: HermitianMatrix/{Jacobian, GramDensity, Lebesgue, Corner},
    SymmetricMatrix/{Inv, Cholesky, Congruence}, SelfAdjointMatrix/SpectralIntegration,
    MultivariateGamma, `Triangular.lean`, `GramFactorization/Uniqueness.lean`. This found F01.
    There is no complex Cholesky, complex inversion, complex multivariate gamma, matrix beta or
    matrix Laplace transform at the pin.
  - Roadmaps on main: a grep for symmetric-cone, Gindikin, matrix-beta and Dirichlet keywords
    found no other owner.
  - Open PRs from `survey/open-prs.tsv`: #5473 and #4351 only touch the scope.
- **Statements at small cases, by hand or in python.**
  - m = 0 for every statement, including the Dirichlet `k = 0` case and `lintegral_rect_polar`.
  - m = 1 for every Jacobian and integral.
  - The triangular Jacobian at m = 2 over `ℂ` (`4 t₁₁³ t₂₂`, derived by hand).
  - `spectralConstant` against Muirhead and MPH (m = 2, 3), and the Gaussian/Mehta identity.
  - The 2.6 constant at `(l, m) = (1, 1), (2, 1)`.
  - The log-coordinate cancellation.
  - The inversion constant `2^(n−m)/(2π)^n` from the coordinate pairing.
  - `Δ_s(S⁻¹)` from the Cholesky substitution.
  - The scaled and vector beta routes.
  - The beta-prime substitution.
  - The 1.1 Checks.
  - Python (`prereview-work/checks2.py`, `checks3.out`, `dirichlet_mc.py`): 2.4 test function,
    3.4 values at m = 1, 2, the 3.3 negative control `0.596347`, the 2.5 negative control
    `1.042191` / `2.350402`, and the 4.1 sum `3.948264`.
- **Locators against the PDFs**, printed pages via page headers:
  - FK: III.4.2 p. 52, VI.3.9–10 p. 114, VII.1.1 p. 123, VII.1.2 p. 124, VII.1.3 pp. 124–125,
    VII.1.7 p. 130.
  - Muirhead: 2.1.6 p. 58, 2.1.8 p. 59, 2.1.9 p. 60, 2.1.11 p. 61, 2.1.14 p. 66, 2.1.15 p. 70,
    3.2.17 p. 104, A9.7 p. 592.
  - Gupta–Nagar: Definition 1.4.1, (1.4.3), (1.4.4) p. 18; Theorem 1.4.1, (1.4.6) p. 19;
    Theorem 1.4.2, (1.4.9) p. 20; Definition 1.4.4, Theorem 1.4.3 p. 21.
  - MPH: §1.6 p. 39; Theorems 1.6.5/1.6a.5 p. 44, 1.6.6/1.6a.6 p. 45, 1.6.7/1.6a.7 p. 47;
    (5.1a.3) p. 292; (5.3a.2), (5.3a.4) p. 305.
  - Terras: Proposition 1.2.1 p. 45, Exercise 1.2.2 p. 46, (1.45) and Exercise 1.2.4 p. 47,
    Proposition 1.2.3 p. 49.
  - Herz: pp. 478, 479 ((1.1)), 480, Lemma 1.4 p. 482.
  - Chikuse: Lemma 1.5.1 p. 19, Lemma 1.5.2 p. 20.
  - Gindikin: Theorem 2.1 p. 22, (2.30) and Definition 2.4 p. 24.

  All numbers and pages match. The content mismatches are C01–C03.
- **Prior formalization.**
  - lean-SFMAT `56546ba`: the three files named are free of `sorry` for the credited declarations;
    C13 adds one more.
  - lean-DLMF `7c949a24`: the six `DLMF/MatrixArgument/` files named have no `sorry` and import no
    sorried module. `multivariateGamma_ofReal` in `Basic.lean` backs the "identification" claim.
- **Form.**
  - Lines ≤ 100 in all files; no TeX outside code spans; no code span broken across lines.
  - `metadata.toml` holds `topic` only.
  - Heading order and "## Beyond this roadmap" are as in the template.
  - The README says nothing about Tau Ceti after the pin.
