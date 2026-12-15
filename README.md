# Directed Low Rank MSO Is Slice-Wise Polynomial

**An affirmative answer to Question 28 of *Low Rank MSO* (LICS 2026).** Every property of finite directed graphs definable in the paper's directed low rank MSO is decidable in polynomial time.

Replace each vertex by a core, an out-port and an in-port. Interpret directed arcs through ordered port pairs in the resulting undirected graph. A coherent lift of any admissible source cut has bounded undirected cutrank; a first-order guard retains exactly the original cut-diversity threshold. Published Corollary 5 then supplies the polynomial-time checker for each fixed translated sentence.

- [Proof PDF](paper/main.pdf) and [LaTeX](paper/main.tex)
- [Source question and overlap audit](TARGET.md)
- [Adversarial review](REVIEW.md)
- [Lean reduction](lean/DirectedLowRank.lean) and [build log](lean/build.log)
- [Independent exact verifier](verification/verify.py) and [replay log](verify.log)

## Reproduce

Run the independent checks from the project root:

```sh
python3 verification/verify.py
```

For a fresh Lean checkout, install the toolchain named by `lean/lean-toolchain`. From `lean/`, obtain the pinned Mathlib dependency and its cache with `lake exe cache get`, then run `./build.sh`. The build script uses the sprint lock, enables warnings as errors, and records `#print axioms` for the main lemmas. The check covers the new semantic compiler; it does not formalize the proof of the published model-checking theorem.

To rebuild the paper with a standard LaTeX installation, run `pdflatex main.tex` twice in `paper/`.

This is a local research artifact, not an assertion of venue acceptance or of any external publication.
