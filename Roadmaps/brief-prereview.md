# Brief: independent pre-review of one SFMAT roadmap draft

You review ONE roadmap draft `~/lean-SFMAT/Roadmaps/<Name>/`. Its files are README.md,
Suggested.lean, metadata.toml and body.md; body.md is the PR description and its line 1 is the
title. The draft is reviewed before it is filed as a pull request to TauCetiProject/TauCetiRoadmap.

Its upstream reviewer is an AI review bot plus human maintainers. Your job is to find, before they
do, everything they would flag, and more. Be adversarial. You did not write the draft; do not trust
its notes.

Do NOT edit anything except your output file:
- never edit or build in `~/lean-SFMAT/SFMAT/` or `~/lean-DLMF`;
- never edit any file in the worktree `/export/scratch1/braams/tauceti-roadmap-main` or in
  `/ufs/braams/TauCetiRoadmap`;
- never commit, push or post;
- never put a token in a file or prompt.

## Read first

- **The standard the draft must meet:**
  - `/export/scratch1/braams/tauceti-roadmap-main/README.md`, "Writing a roadmap" through "Filing a
    roadmap" (lines ~1121–1400);
  - `CONTRIBUTING.md` there;
  - `/ufs/braams/TauCetiRoadmap/ROADMAP-LESSONS.md`, which is binding;
  - `/ufs/braams/TauCetiRoadmap/CLAUDE.local.md`.
- **How the upstream bot reviews.** Read two of
  `~/lean-MSSS/Roadmaps/{SecondOrderRandomFields,FiniteGibbsPointProcesses,DeterminantalPointProcesses}/upstream-review*.md`
  in full. Their format is your output format.
- **Family context.**
  - `~/lean-SFMAT/Roadmaps/roadmap-plan.md`, the family plan: owners on main, sibling split, owner
    decisions.
  - `~/lean-SFMAT/Roadmaps/brief-roadmap.md`, the drafting brief: pins and the compile command.
  - `~/lean-SFMAT/Roadmaps/survey/overlap-*.md`, the ownership surveys.
- **The draft.** Read its README.md, Suggested.lean, metadata.toml and body.md. Leave its notes.md
  until you have formed your own findings. After that you may check whether a point is already
  argued there. An argument in notes.md that is not in the README does not answer a finding.

## Check

1. **Statements.**
   - For every Lean-named headline, the hypotheses match the README both ways, and every
     conclusion attached to the bullet is a conjunct.
   - Try small and degenerate cases and compute both sides in `python3 -I`:
     - m = 1, which must reduce to the scalar formula;
     - m = 2, real and complex;
     - boundary parameters (Re a = r exactly);
     - Y = 0, Y = I, rank-one arguments.
   - Check normalizations: coordinate versus trace-form Lebesgue measure; Faraut–Korányi versus
     Muirhead constants; the factor in Γ_m; `d_*X`.
   - Look for junk values: `Γ(0) = 0` in Mathlib, `x/0`, `Real.log 0`, `toReal ⊤`, non-integrable
     Bochner integrals, cpow of a non-positive base.
   - For a doubtful statement, try to prove `False` or find a counterexample in Lean, in a scratch
     copy under `~/lean-SFMAT/Roadmaps/<Name>/prereview-work/`.
2. **Sources.**
   - Check every locator against the PDF in `~/lean-SFMAT/References/` (`pdftotext -layout -f P -l
     Q`; the printed page is not the PDF index): the number, the printed page, the content and the
     source's hypotheses.
   - Flag statements whose source hypotheses were dropped.
   - Flag verbatim quotation of the source.
3. **Owners and suppliers.**
   - Grep main for roadmaps that already own a target, by keyword:
     `git -C /ufs/braams/TauCetiRoadmap show upstream/main:...` and `git grep upstream/main`.
     The worktree above is upstream main and may be read directly.
   - Every copied definition must be verbatim the supplier's current text.
   - The cited supplier section numbers must exist with the cited content.
   - Links go only to roadmaps on main.
   - No result owned on main may be restated as an owned target.
   - Tau Ceti at `f98bd9c` is the pin; check that the consumed names exist there
     (`git -C ~/TauCeti grep -n <name> f98bd9c`). Nothing after the pin may appear in the README.
4. **Lean.**
   - Compile in the worktree:
     `cd /export/scratch1/braams/tauceti-roadmap-main && lake env lean <file>`.
     Build missing Tau Ceti modules with `lake build TauCeti.X`, one lake process at a time.
   - Only `sorry` warnings may remain.
   - Every README code span that looks like Lean occurs in Suggested.lean.
   - Names owned by other roadmaps are prose, not code spans.
   - Definitions never depend on `sorry`.
5. **Form.**
   - Lines ≤ 100 characters.
   - `metadata.toml` contains only `topic` (plus title if the template has one).
   - No status words, PR numbers, or TeX outside code spans in the README.
   - No code span broken across lines.
   - Checks: one fact per bullet. Each owned definition has ≥ 3 Checks including a negative
     control. Sampled Checks name their cases.
   - The headings are as in the template, with exactly "## Beyond this roadmap".
   - body.md is in step with the head: counts, suppliers by section, depends-on listing open PRs
     only, the compile statement, and prior formalization whose credited declarations exist
     without `sorry` in `~/lean-SFMAT/SFMAT/` and `~/lean-DLMF/DLMF/MatrixArgument/`.

## Output

Write `~/lean-SFMAT/Roadmaps/<Name>/prereview-1.md` in the bot's format:
- Verdict: APPROVE or CHANGES NEEDED.
- Summary.
- Findings `F01 (P1|P2)`, each with evidence and the smallest fix.
- Small corrections `C01…`.
- Format notes `N01…`.
- Questions.
- Source issues.
- A "What was checked" list.

Evidence must be concrete: file:line, computed values, PDF page. No praise.

## Report (≤ 200 words)

Give the verdict, the number of F, C and N items, and the F items in one line each.
