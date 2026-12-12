# Roadmap plan: special functions of matrix argument (draft for the owner)

Seven roadmaps covering the 90 gap families of `~/lean-SFMAT/GAPS.md`, minus the families already
owned on main. Items are GAPS/SYNOPSIS numbers. Evidence: `survey/overlap-1-6.md`,
`survey/overlap-7-15.md` (2026-12-12), refreshed at the new roadmap pins.

## Pins

Drafts target the roadmap repo's current pins (upstream main since #4770, 2026-12-09):
Lean 4.37.0-rc1, Mathlib `9a422c5`, Tau Ceti `f98bd9c`. They compile in
`/export/scratch1/braams/tauceti-roadmap-main` (`lake build TauCeti.<Module>` for each Tau Ceti
import, then `lake env lean <file>`). Every Tau Ceti name the surveys marked "latest only" exists at
`f98bd9c` (27 of 27 checked). These are the Hermitian measures and Jacobians, `hermitianLebesgue`,
`closure_posDefMatrix`, the Wishart rank and support results, the unitary quotient and Haar volume,
Andréief `integral_det_mul_det`, and the scalar hypergeometric, Bessel and Laguerre libraries
(43, 16 and 9 files). So they are consumed, not owned. Anything in Tau Ceti after `f98bd9c` falls
under the post-pin rule.

## Owned on main, consumed and never restated

- **EuclideanJordanAlgebras:** 1.1 and 1.3, and 1.2 and 1.4 except the quaternionic `Sp(m)`
  diagonalization and `Δ(P(x)y) = Δ(x)²Δ(y)`.
- **StandardDistributions Layer 6:** the real cases of 2.1, 2.2, 3.1, 4.3 and 14.1, and the det and
  mean moments of 14.2.
- **RandomMatrices:** the β = 1, 2 cases of 2.3 (§5.2), HCIZ 13.3 (§5.4), Andréief 13.4 (§8.2), and
  the C = I eigenvalue laws of 14.4 and 14.5 (§5.3).
- **JackIntegralTransforms:**
  - 5.5, 5.7 and 5.8 in eigenvalue variables;
  - 7.6, the 1F0 binomial, and the two-argument 0F0 kernel `J_k` (§1.2);
  - the Y = I eigenvalue forms of 6.4–6.6 (§§2.1–2.2).

  Its `k` is our θ, so it covers all three fields.
- **Other roadmaps on main:**
  - MacdonaldPolynomials §3.1 and FiniteGelfandPairs §3.2: the Jack side of 5.6.
  - SpecialFunctionsGroupModels §5: the generic Gelfand theorems behind 5.1–5.2.
  - SymmetricFunctions §3.2: the value in 13.1.
- **Every m = 1 case:** the scalar roadmaps GH, HG, CF, BS, LJ, MGB and HS. These give the size-one
  Checks.

## Family

| # | Roadmap (directory) | Items | Size | Consumes (family) |
|---|---|---|---|---|
| 1 | GammaBetaAndLaplaceIntegralsOnMatrixCones | 1.4 (det law), 1.5, 1.6, 2.1–2.5 (beyond SD/RM), 3.1–3.4, 4.1–4.4 | ~32 | — |
| 2 | RieszDistributionsAndFractionalIntegralsOnMatrixCones | 3.5–3.7, 4.5, 4.6 | ~20 | 1 |
| 3 | ZonalPolynomialsOfMatrixArgument | 5.1, 5.2, 5.4, 5.5 (matrix form), 5.6 (identification with Jack α = 1/θ), 6.1–6.6 (matrix forms), 15.2 | ~35 | 1 |
| 4 | HypergeometricFunctionsOfMatrixArgument | 7.1–7.5, 7.6 (matrix packaging), 8.1–8.4, 9.4, 15.1, 13.1 (adapter), 13.2, 13.3 (series side) | ~28 | 1, 3 |
| 5 | GaussAndConfluentFunctionsOfMatrixArgument | 9.1–9.3, 9.5, 10.1–10.5, 15.3–15.6 | ~28 | 1, 4 |
| 6 | BesselFunctionsOfMatrixArgumentAndHankelTransforms | 11.1–11.5, 11.8, 11.9, 12.1–12.7 | ~30 | 1, 3, 4, 5 (10.1, 10.2) |
| 7 | MatrixVariateDistributionsAndLatentRoots | 14.1 (complex field, Riesz identification), 14.2 (zonal), 14.3–14.7 | ~24 | 1, 3, 4, 5, 6 |

Waves:
- **Wave 1:** roadmap 1.
- **Wave 2:** roadmaps 2 and 3, which are independent of each other.
- **Wave 3:** roadmap 4.
- **Wave 4:** roadmap 5.
- **Wave 5:** roadmap 6.
- **Wave 6:** roadmap 7.

Roadmap 6 needs only 10.1 and 10.2 from roadmap 5. If waiting is costly, those two could be moved
into roadmap 4.

## Beyond (named in the Beyond sections)

- **11.6–11.7, Rösler's product formula and the matrix Bessel hypergroup.** They need a matrix-ball
  measure, overlap densities of frames and hypergroup foundations. This is a candidate eighth
  roadmap after 6.
- **The quaternionic model where it needs `Sp(m)` diagonalization and Haar measure** (1.2, 2.3, 5.1
  at d = 4). These have no owner and no Mathlib support.
- **The abstract symmetric-cone generality** (Faraut–Korányi chs. VI–XV) beyond the matrix models.

## Decisions (owner confirmed 2026-12-12: real + complex models; wave 1 first)

1. **Fields.** Real and complex models throughout; Tau Ceti has both measures at `f98bd9c`. Results
   for a general Jack parameter go in eigenvalue form through JIT. The quaternionic model appears
   only where EJA supplies it, otherwise it goes to Beyond.
2. **Extensions of others' roadmaps.** The determinant law (1.4) and the 5.7 box rule stay in
   roadmaps 1 and 3, not as edits to EuclideanJordanAlgebras and JackIntegralTransforms.
3. **Title form.** "Special Functions of Matrix Argument: <Topic>".
4. **Prior formalization.** Each roadmap lists `SFMAT/` targets proved without `sorry` and the
   proved lean-DLMF `MatrixArgument` declarations. The owner pushes both before filing.
5. **Pipeline.** Pipeline as for MSSS:
   - drafts in `~/lean-SFMAT/Roadmaps/<Name>/` (README, Suggested.lean, metadata.toml, notes.md,
     body.md);
   - independent pre-review, then fixes;
   - report to the owner, and filing only on the owner's word.

   Waves are drafted in order, since later roadmaps copy earlier definitions.

## Sources per roadmap (PDFs in `References/`; locators to be checked by the drafters)

1. Faraut–Korányi, Muirhead chs. 2–3, Mathai 1997, Gupta–Nagar, Mathai–Provost–Haubold 2022, Herz,
   Terras 2016, Gindikin 1964, Chikuse, Hua.
2. Faraut–Korányi ch. VII, Gindikin 1975, Mathai 2014, Mathai–Haubold 2008/2011, Mathai 2024.
3. Faraut–Korányi chs. XI–XII, Gross–Richards, Takemura, Muirhead ch. 7, James 1964, Constantine,
   Koev–Edelman, Helgason, Terras.
4. Muirhead ch. 7, Gross–Richards, Faraut–Korányi ch. XV, James, Constantine, Takemura,
   Koev–Edelman.
5. Faraut–Korányi ch. XV, Muirhead §7.5, Herz, Butler–Wood 2002/2003, Mathai 1997.
6. Herz, Faraut–Korányi ch. XV, Muirhead §7.6, Terras, Chikuse, Butler–Wood 2003.
7. Muirhead chs. 3, 9, 10, James, Constantine, Gupta–Nagar, Chikuse, Mathai–Provost–Haubold,
   Forrester.
