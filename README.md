# Tight sets and one added speed in the lonely runner problem, with Lean-certified spectrum values

Author: Vico Bonfioli (GitHub: ElVec1o). Version 1.0.2 (2026-12-28). Not peer reviewed; no human expert has read this paper.
Licence: code Apache-2.0, paper and text CC-BY-4.0 (see `LICENSE.md`).

## What this is

Paper P5: a short paper of 18 pages, `paper/paper.pdf` (source `paper/paper.tex`).

For a finite set V of positive integers let ML(V) = max over real t of min over v in V of the distance from tv to the nearest integer. The paper proves an exact formula for ML(V + {x}) for every integer x >= 2(max V)^2, an effective form of a mechanism of Kravitz; uses a resonant insertion theorem to relate the questions whether ML(V) > 1/(|V|+1), whether V is tight (ML(V) = 1/(|V|+1)) and whether ML(V) >= 1/|V|; shows that deciding whether one added speed changes ML is NP-hard; tabulates exhaustive windows for up to eight speeds; and certifies in Lean 4 the known six- and seven-speed values 5/33 and 3/23. Nothing here bears on the truth of the Lonely Runner Conjecture.

## Summary

1. Exact formula ML(V + {x}) = max over local maxima t1 of f_V of Psi_x(t1), for every integer x >= 2(max V)^2 (a paper proof).
2. Reductions: if the strict question 'ML(U) > 1/(|U|+1)?' is NP-hard then LONELY is NP-complete at the threshold 1/|V|; whether it is NP-hard is open.
3. Deciding whether adding one speed leaves ML unchanged is NP-hard (inert speeds).
4. Exhaustive window tables for n = 2,...,8 speeds; for 4 <= n <= 7 the entries are theorems of Yi, Gill, Kim and Bu, the n = 8 row (height 24) is an independent recomputation of data already published: the census of Yi, Gill, Kim and Bu to height 256 (arXiv v3, Proposition 20.2 and Table 4) and that of Cordella to height 40 (Section 6.3).
5. Lean 4: kernel certificates of ML = 5/33 for {1,5,6,11,16,17} and ML = 3/23 for {1,2,3,4,5,7,18} (values known from the literature; the certification is ours), the denominator lemma, and the one-sided form of the Fan-Sun extension lemma.

## Structure

- `paper/` : `paper.tex` and `paper.pdf` (18 pages).
- `lean/` : the Lean 4 sources the paper cites (`lean/LRSpectrumFull/LonelyNP.lean`, `LonelyNPWindow.lean`, `LonelyNPSearch.lean`; byte-identical copies of the files of the archive version 1.2.1), `LRSpectrumFull.lean` (root module), `AxiomAudit.lean`, and `lakefile.toml`, `lean-toolchain` (Lean v4.30.0), `lake-manifest.json` (Mathlib v4.30.0), copied unchanged from the archive.
- `scripts/check_lean.sh` : compiles the three modules in import order, then the audit.
- `scripts/set_release_date.sh` (release bookkeeping), `SHA256SUMS`, `CHANGES.txt` (what this repository contains and how it was assembled).

## Lean files and audit

Import closure of the files the paper cites: `LonelyNPSearch` imports `LonelyNPWindow`, which imports `LonelyNP`, which imports Mathlib only. These are the three modules here.
`lean/LRSpectrumFull/AxiomAudit.lean` is the archive's audit file with its module list restricted to these three modules: it fails to
compile if any theorem of them depends on an axiom other than `propext`, `Classical.choice`, `Quot.sound`. **It has not been compiled
in this layout** and has not been run for this repository. For the archive, version 1.2.1 records an audit over 52 modules and 3,692
theorem constants (RESULTS.md, LN-1 of the archive); in the development tree the audit has since been extended to 58 modules and 3,946
theorem constants; these figures belong to the archive and the development tree, not to this repository.
To check: install Lean v4.30.0 and a Mathlib v4.30.0 project with built oleans, then `scripts/check_lean.sh /path/to/mathlib-project`
(raw `lean`, one process at a time; one Lean process of this kind of project can take several GB; do not run a bare `lake build` on a small machine).

## Relation to other deposits (DOI chain)

- This repository, version 1.0.2 (2026-12-28): corrected the description of the n = 8 row (it is an independent check of published census data, not an unpublished entry; no computation or claim changed). The version DOI of 1.0.2 is assigned by Zenodo at release.
- Version 1.0.1 (2026-12-24), version DOI 10.5281/zenodo.25602193: corrected four statements of the paper that were outdated against our earlier paper below (the 3/(3n+2) family, the value 3/41, the tightness of {1,...,a-1} u {a+1,2a}, and the order of gamma(n)); no claim added.
- Version 1.0.2 (2026-12-28), version DOI 10.5281/zenodo.25723084: corrected the description of the n = 8 row of the table (independent recomputation of data already published by Yi, Gill, Kim and Bu and by Cordella; no priority claimed for n = 8); no computation, theorem, Lean file or script changed.
- Version 1.0.0 (2026-12-23): version DOI 10.5281/zenodo.25553522; concept DOI 10.5281/zenodo.25553521 (all versions).
- Earlier paper used by the corrections: "Exact loneliness values of dilated one-entry replacements of {1,...,N}, and the failure of Kravitz's original spectrum conjecture", version 1.0.0, version DOI 10.5281/zenodo.24531020 (concept DOI 10.5281/zenodo.24531019), repository https://github.com/ElVec1o/lonely-runner-one-entry-values; its Lean sources (Value.lean: theoremV, theoremV_tight_iff; Cor.lean: corA_c, inst_13_12_3, inst_31_30_3; CThm.lean: no_inv_sq_lower_bound) are in version DOI 10.5281/zenodo.24531012 (repository lonely-runner-near-tight-lean). They are not part of this repository.
- The results of the Lonely Runner programme used by the paper (identifiers of `RESULTS.md`, theorems and checks) are in the archive
  "Deciding loneliness is NP-complete: papers, Lean 4 sources and exact checks", version 1.2.1, version DOI 10.5281/zenodo.25549988
  (concept DOI 10.5281/zenodo.25525017), repository https://github.com/ElVec1o/lonely-runner-np-complete. The paper cites the archive for every result
  it uses without proof.

## AI assistance

The theory and the text were produced with the assistance of Anthropic's Claude models: AI-assisted theory, independent AI referee runs
with exact-arithmetic code, and AI-written code. No AI system is an author. No human expert has read the paper. The author, Vico Bonfioli,
directed the work, selected the results and takes responsibility for the text.

## Limitations

The Lean part is three files (LonelyNP, LonelyNPWindow, LonelyNPSearch) and covers only the values, the denominator lemma and the one-sided extension bound; the exact formula, the reductions, the NP-hardness theorem and the window tables are paper proofs or computed data and are not machine-checked. Nothing is formalised at the level of complexity classes. The audit file in this repository is the archive's audit restricted to the three modules and has not been compiled in this layout (see Lean section). No priority is claimed for the values for n <= 8, which are in the literature (Cordella; Fan and Sun; Jain and Kravitz; Yi, Gill, Kim and Bu). The hardness results are weak (speeds in binary; a pseudo-polynomial algorithm exists). The paper is not peer reviewed.
