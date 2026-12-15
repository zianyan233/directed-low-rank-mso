# Source and verification

[LICS 2026 · Bojańczyk et al., Low Rank MSO, §7, Question 28, p. 22:19](https://drops.dagstuhl.de/storage/00lipics/lipics-vol380-lics2026/LIPIcs.LICS.2026.22/LIPIcs.LICS.2026.22.pdf#page=19) is due to Mikołaj Bojańczyk, Michał Pilipczuk, Wojciech Przybyszewski, Marek Sokołowski and Giannos Stamoulis. Their [published paper](https://doi.org/10.4230/LIPIcs.LICS.2026.22) defines the directed cut model in §7, pp. 22:18–19. Diversity counts the distinct rows plus the distinct columns of the matrix of ordered atomic pair types. Both arc directions matter. The target uses the colored undirected model allowed in [§2, p. 22:5](https://drops.dagstuhl.de/storage/00lipics/lipics-vol380-lics2026/LIPIcs.LICS.2026.22/LIPIcs.LICS.2026.22.pdf#page=5).

The lift preserves a cut only when the three copies of each vertex stay together. No core edge crosses such a cut. The two remaining port blocks each have rank at most the smaller of the row and column profile counts. Their total rank is thus at most the directed diversity. Rank alone does not enforce exact admissibility: splitting two isolated vertices gives diversity two but lifted rank zero. The extra first-order guard checks the threshold in both directions.

## Formal and computational scope

[DirectedLowRank.lean](lean/DirectedLowRank.lean) was checked with Lean 4.33.1 and warnings treated as errors. [Mathlib v4.33.1](lean/lake-manifest.json) is pinned at `0df444a360eaa60ab8c11dca51a86af692955474`. The [seven axiom reports](lean/axioms.log) use only `propext`, `Classical.choice` and `Quot.sound`.

- `encode_symmetric`, `encode_loopless` and `decode_encode` check simplicity of the encoding and recovery of directed arcs.
- `coherent_iff` characterizes exactly the lifted sets. `cutRank_bounded` proves the sufficient rank bound of one plus twice the diversity. `foBound_iff` checks the profile-count test.
- `compile_correct` proves preservation for the encoded source formulas and assignments. The target treats core quantification and the two first-order tests as semantic abbreviations.

The [paper](paper/main.pdf) gives the ordinary first-order expansions, the sharper rank bound, the empty-input case and the application of the published undirected model-checking theorem. Lean does not formalize that external complexity result or a general flip-reachability translation.

The [Python replay](verification/verify.py) checks 4,627 digraphs, 69,701 coherent cuts, 33,809 arbitrary encoded subsets and 498 formula comparisons. It also detects three deliberate errors: dropping the diversity guard, splitting a triple and transposing an arc. These [finite checks](verification/verify.log) supplement the proof.

## Provenance and reproduction

The [source revision](https://github.com/zianyan233/directed-low-rank-mso/tree/ff5878bd06a2f2381016e461747f3d3a51283ea9) used a working label rather than a personal byline. Its original [MIT notice](LICENSE) is retained verbatim. The manuscript now uses the collection byline and clarifies the source citation and formal scope. The Lean port changes module visibility and qualifies the axiom queries without changing the theorem statements or proofs. The Python checker is unchanged.

From the repository root with Bash, Python 3.10 or later (standard library), Elan and pdfLaTeX, check the distributed files before rebuilding the PDF. The initial dependency download needs network access.

```bash
set -eo pipefail
sha256sum -c SHA256SUMS
python3 -I -B verification/verify.py | diff -u verification/verify.log -
(cd lean && lake exe cache get)
bash lean/verify.sh
(cd paper && pdflatex -halt-on-error main.tex && pdflatex -halt-on-error main.tex)
```

AI tools assisted research, writing, formalization and internal checks. No personal review, external peer review or priority is claimed.
