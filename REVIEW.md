# Adversarial review: LICS 2026 Question 28

This is an internal adversarial review, not an external referee report or a claim of acceptance.

## Does the proof address the actual question?

Yes: it uses the Section 7 definition on a directed graph, with **both arc directions** in an atomic pair type and with the **sum** of the distinct-row and distinct-column counts. Cross-cut equality is always false, so retaining the two diagonal arc bits and the two cross-arc bits is enough even if loops are allowed. For loopless graphs the diagonal bits are constants. The construction uses the two opposite sides of a cut, not the misprinted repetition of the inside side in the prose description of the column index. No result about directed flip-reachability is assumed or inferred.

## Can the interpretation introduce false arcs?

The core, out and in ports are disjoint unary colors. A core vertex has exactly its own out and in ports as neighbors. Consequently the decoding formula for an ordered pair has exactly one candidate out–in pair. The graph itself is undirected, but reading the first vertex through its out port and the second through its in port is ordered. In particular, an isolated arc and its reverse decode differently. An input loop is represented by an edge between distinct ports, not by an undirected loop.

## Does the new quantifier have the right witness set?

There are two hazards, checked separately.

1. A target cut need not be a union of fibres. The first-order coherence formula forces agreement across every core-to-port edge and hence makes the cut the unique lift of its core restriction.
2. Low target rank does not imply the exact directed diversity bound. On the edgeless two-vertex digraph with a one-vertex cut, the coherent encoded cut has rank zero but the directed diversity is two. The exact first-order guard is therefore essential. The verifier exhibits a sentence whose answer changes if that guard is removed.

For a true source witness, every row of the lifted matrix is either zero, an outgoing projection of an original row type, or an incoming projection of an original row type. Fibre edges cannot cross. Thus the rank bound admits every legitimate witness. Independently, ordering the row ports as out, in, core and the column ports as in, out, core makes the two directed cut matrices diagonal blocks; one is transposed. Exact Gaussian elimination checks this stronger identity. Neither argument enumerates all cuts in the polynomial-time algorithm.

## Is the diversity guard actually first-order?

For fixed integer (k), expand the finite disjunction over (r+cle k). The bound of (r) distinct row types says that among any (r+1) core vertices on the inside, two have equal types against every outside core. Distinctness is on **profiles**, not just vertices. The corresponding column test interchanges the sides but retains the ordering of the pair type. The expansions quantify only over vertices and do not need to order the input. They work with empty sides and with zero bounds: if the column side is empty, all rows are empty profiles, but there is still **one** distinct row if the row side is nonempty. The source and target guards handle that convention.

## Does this retain all quantifier alternation?

The proof checks truth with free vertex and set assignments, not just top-level existential sentences. Boolean connectives, including negation, and first-order quantification commute with the interpretation. Monadic existential quantification is correct in both directions by witness lifting and restriction. Universal quantification is dual. The replay includes nested and shadowed set variables. Empty input is handled by direct evaluation of the fixed sentence (there is only one set).

## Where does the polynomial bound come from?

The encoding has (3n) vertices and (2n+|A|) edges and is constructed in polynomial time. Monadic bounds and the translated sentence are fixed with the original property. The target theorem is **Corollary 5 of the source paper**, which explicitly permits vertex colors. Replacing it with brute-force enumeration of low-rank cuts would not be a proof of polynomial time. We do not claim an FPT bound or a deterministic-logspace algorithm.

## Verification boundary

Lean checks the new reduction: symmetric loopless encoding, directed-arc recovery, coherence, the cutrank bound over `ZMod 2`, equivalence of the finite first-order diversity test, and semantic preservation for the formula compiler. The closed-sentence polynomial-time consequence invokes published Corollary 5 in the written proof; its proof is not imported as an unchecked Lean axiom. The Python replay is independent finite corroboration, not a proof by sampling. See `verify.log` and `lean/build.log` for the recorded executions.
