# Brief: ownership survey for a TauCeti roadmap family on special functions of matrix argument

The owner's project `~/lean-SFMAT/` (read-only for you) inventories special functions of matrix
argument: `SYNOPSIS.md` (91 entries, 15 sections, with a reference guide), `STRUCTURE.md`
(coverage in Mathlib, Tau Ceti and lean-DLMF), `GAPS.md` (90 gap families with Lean shapes and
routes), `FORMALIZATION.md` (which gaps the Lean code `SFMAT/` states and proves), `SFMAT-bib.md`,
`References/*.pdf`. lean-DLMF's matrix chapter is `~/lean-DLMF/DLMF/MatrixArgument/`.

The goal is a coherent family of TauCeti roadmaps (6–9 roadmaps of 20–45 Lean-named headlines
each) covering these gaps. Before the family is designed we need to know, for every gap family,
who already owns it or something close to it, so that no roadmap duplicates an owner.

## Your assignment

Sections given in your prompt. For each gap family `k.l` of those sections (GAPS.md numbering):

1. **Roadmaps on main** (`/ufs/braams/TauCetiRoadmap`, read with `git show
   upstream/main:TauCetiRoadmap/<Name>/README.md`; list in `~/lean-SFMAT/Roadmaps/survey/
   main-roadmaps.txt`). Search by keyword (`git grep -i -n '<kw>' upstream/main --
   'TauCetiRoadmap/*/README.md'`) for the objects and named theorems of the family. Candidates to
   read in full at least: EuclideanJordanAlgebras, JackIntegralTransforms,
   FiniteGelfandPairsAndZonalPolynomials, SymmetricFunctions, RandomMatrices, SiegelModularForms,
   SpecialFunctionsGeneralizedHypergeometric, SpecialFunctionsHypergeometric, SpecialFunctionsBessel,
   LaguerreJacobi, SpecialFunctionsRankOneSymmetricSpaces, RealSemisimpleLieGroups,
   StiefelPolarRetraction, the MathematicalStatistics* roadmaps (Wishart, Hotelling, multivariate
   normal), ExponentialCone, OperatorMonotoneFunctionsAndMatrixMeans, HorosphericalHomogeneousSpaces.
   Record owner, section number(s), and whether it owns the family fully, partly (which part), or
   only a scalar/rank-one case or an ingredient.
2. **Open PRs** (list `~/lean-SFMAT/Roadmaps/survey/open-prs.tsv`; read a PR's files with
   `git -C /ufs/braams/TauCetiRoadmap fetch -q upstream pull/<N>/head:pr<N>` then `git show
   pr<N>:TauCetiRoadmap/<Dir>/README.md`; never check out). Note in particular #5473 (Jack
   Dunkl–Laplace), #3199 (QuadraticFormsAndMultivariateTests), #3508 (AsymptoticExpansions
   multivariate Laplace).
3. **Tau Ceti** at the roadmap-repo pin `2fd255d` (`git -C ~/TauCeti grep -n <name> 2fd255d`) and
   at latest `origin/main` (git only; never check out ~/TauCeti): STRUCTURE.md names Tau Ceti
   declarations at `d91980b`; check which exist at 2fd255d and which only later.
4. **lean-DLMF** `DLMF/MatrixArgument/`: proved (no sorry, by `grep`/obvious) vs admitted.
5. **SFMAT** `SFMAT/`: the anchor declaration and its status from FORMALIZATION.md.

Then give a **split proposal** for your sections: which gap families belong together in one
roadmap, which belong to (or should extend) an existing roadmap, which are Beyond (too large,
or need missing foundations), and the natural dependency order. Respect existing owners: a
family owned on main is consumed, not restated.

## Output

`~/lean-SFMAT/Roadmaps/survey/overlap-<label>.md` (label in your prompt): one table row per gap
family (number, short name, owners on main with sections and extent, open PRs, Tau Ceti pin/
latest, DLMF, SFMAT status), then the split proposal, then a list of the sources (PDFs present)
that carry each proposed roadmap. Facts only, each with its file/section evidence. Report in
≤ 300 words: the split proposal and the main owners found.

Read-only everywhere except your output file. Never commit, push or post. `GITHUB_TOKEN`, if
used, only in the Authorization header to api.github.com; never print it.
