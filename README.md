# Directed Low Rank MSO Is Slice-Wise Polynomial

[![DOI](https://zenodo.org/badge/DOI/10.5281/zenodo.25225125.svg)](https://doi.org/10.5281/zenodo.25225125)

Yuanhongde Wang ([ORCID](https://orcid.org/0009-0002-0915-1481)) · Independent preprint · 15 December 2026

[Paper](paper/main.pdf) · [LaTeX](paper/main.tex) · [Lean](lean/DirectedLowRank.lean) · [Verification and provenance](STATUS.md) · [MIT license](LICENSE)

**Problem source:** [LICS 2026 · Bojańczyk et al., Low Rank MSO, §7, Question 28, p. 22:19](https://drops.dagstuhl.de/storage/00lipics/lipics-vol380-lics2026/LIPIcs.LICS.2026.22/LIPIcs.LICS.2026.22.pdf#page=19).

> Can every property of directed graphs definable in low rank MSO be decided in polynomial time?

**Yes, for each fixed sentence.** Replace every vertex by a core, an out-port and an in-port. Their colors let an undirected graph record both arc directions. A set in the new graph must treat all three copies alike. A first-order test then selects exactly the cuts allowed by the original diversity bound. Corollary 5 of [Low Rank MSO](https://doi.org/10.4230/LIPIcs.LICS.2026.22) gives the polynomial-time algorithm on the resulting vertex-colored undirected graph.

The polynomial may depend on the sentence, including its quantifier bounds. This is not a fixed-parameter tractability or logspace result, and it does not answer the separate directed flip-reachability question. LICS is the venue of the source problem, not this preprint.

AI tools assisted research, writing, formalization and internal checks. No personal review, external peer review or priority is claimed.
