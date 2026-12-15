STATUS: SOLVED

**Lane 31 — affirmative answer to LICS 2026, Question 28.** Every fixed sentence of directed low rank MSO in the paper's cut-diversity model is decidable in polynomial time on finite directed graphs.

The proof uses a three-copy reduction to undirected low rank MSO. The lifted cutrank bound admits every source witness, and a first-order guard recovers the exact source witness set. The final polynomial-time result uses the original paper's Corollary 5.

- [Exact target and deduplication](TARGET.md)
- [Complete proof PDF](paper/main.pdf) and [LaTeX source](paper/main.tex); all three compiled pages reopened and inspected
- [Adversarial review](REVIEW.md)
- [Exact verifier](verification/verify.py) and [log](verify.log): 4,627 digraphs, 69,701 coherent cuts, 33,809 arbitrary encoded subsets, and 498 formula comparisons
- [Lean source](lean/DirectedLowRank.lean) and [log](lean/build.log): Lean 4.36.0 with pinned Mathlib, warnings treated as errors, exit 0 under the shared sprint build lock, no proof gaps, and only standard axioms (propositional extensionality, choice and quotient soundness) in the printed dependencies

This is a local result and package; no remote publication or submission was made.
