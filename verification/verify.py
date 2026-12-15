#!/usr/bin/env python3
"""Exact finite checks of the directed-to-undirected compilation (stdlib only)."""

CORE, OUT, IN = range(3)


def pairs(n, loops):
    return [(x, y) for x in range(n) for y in range(n) if loops or x != y]


def digraphs(n, loops):
    positions = pairs(n, loops)
    for mask in range(1 << len(positions)):
        yield n, {(x, y) for i, (x, y) in enumerate(positions) if mask >> i & 1}


def encode(n, arcs):
    adjacency = [set() for _ in range(3 * n)]

    def link(a, b):
        adjacency[a].add(b)
        adjacency[b].add(a)

    for v in range(n):
        link(3 * v + CORE, 3 * v + OUT)
        link(3 * v + CORE, 3 * v + IN)
    for a, b in arcs:
        link(3 * a + OUT, 3 * b + IN)
    return adjacency


def decode(adjacency):
    return {(x, y)
            for x in range(len(adjacency) // 3)
            for y in range(len(adjacency) // 3)
            for o in adjacency[3*x + CORE] if o % 3 == OUT
            for i in adjacency[3*y + CORE] if i % 3 == IN
            if i in adjacency[o]}


def subsets(n):
    for mask in range(1 << n):
        yield frozenset(i for i in range(n) if mask >> i & 1)


def lift(cut):
    return frozenset(3*v+p for v in cut for p in (CORE, OUT, IN))


def restrict(cut):
    return frozenset(u//3 for u in cut if u % 3 == CORE)


def coherent(adjacency, cut):
    return all((x in cut) == (y in cut)
               for x in range(0, len(adjacency), 3)
               for y in adjacency[x])


def cut_diversity(n, arcs, cut):
    other = sorted(set(range(n)) - cut)
    side = sorted(cut)

    def atom(u, v):
        return ((u, u) in arcs, (v, v) in arcs, (u, v) in arcs, (v, u) in arcs)

    return (len({tuple(atom(u, v) for v in other) for u in side})
            + len({tuple(atom(u, v) for u in side) for v in other}))


def gf2_rank(rows):
    pivots = {}
    for row in rows:
        while row:
            i = row.bit_length() - 1
            if i not in pivots:
                pivots[i] = row
                break
            row ^= pivots[i]
    return len(pivots)


def cut_rank(adjacency, cut):
    return gf2_rank(sum(1 << y for y in adjacency[x] if y not in cut) for x in cut)


def directed_block_rank(arcs, side, other):
    return gf2_rank(sum(1 << y for y in other if (x, y) in arcs) for x in side)


def evaluate(f, model, mode, vertices=None, sets=None):
    vertices = {} if vertices is None else vertices
    sets = {} if sets is None else sets
    n, arcs, adj, recovered = model
    op, *a = f
    if op == "edge":
        p = (vertices[a[0]], vertices[a[1]])
        return p in (arcs if mode == "source" else recovered)
    if op == "eq":
        return vertices[a[0]] == vertices[a[1]]
    if op == "mem":
        x = vertices[a[0]]
        return (x if mode == "source" else 3*x) in sets[a[1]]
    if op == "not":
        return not evaluate(a[0], model, mode, vertices, sets)
    if op == "and":
        return all(evaluate(g, model, mode, vertices, sets) for g in a)
    if op == "ev":
        x, g = a
        return any(evaluate(g, model, mode, vertices | {x: y}, sets) for y in range(n))
    if op == "es":
        x, k, g = a
        if mode == "source":
            feasible = (s for s in subsets(n) if cut_diversity(n, arcs, s) <= k)
        else:
            feasible = (u for u in subsets(3*n)
                        if cut_rank(adj, u) <= 1+2*k and coherent(adj, u)
                        and (mode == "no_guard" or cut_diversity(n, recovered, restrict(u)) <= k))
        return any(evaluate(g, model, mode, vertices, sets | {x: s}) for s in feasible)
    raise AssertionError(op)


def main():
    graphs = cuts = 0
    for n, loops in ((0, True), (1, True), (2, True), (3, True), (4, False)):
        local_graphs = local_cuts = 0
        for _, arcs in digraphs(n, loops):
            adj = encode(n, arcs)
            assert decode(adj) == arcs
            assert all(x not in ns and all(x in adj[y] for y in ns)
                       for x, ns in enumerate(adj))
            for s in subsets(n):
                u = lift(s)
                assert coherent(adj, u) and restrict(u) == s
                rank = cut_rank(adj, u)
                t = set(range(n)) - s
                assert rank == directed_block_rank(arcs, s, t) + directed_block_rank(arcs, t, s)
                assert rank <= 1 + 2 * cut_diversity(n, arcs, s)
                local_cuts += 1
            local_graphs += 1
        print(f"n={n} loops={loops}: digraphs={local_graphs} coherent_cuts={local_cuts}")
        graphs += local_graphs
        cuts += local_cuts

    split = ("ev", "x", ("ev", "y", ("and", ("mem", "x", "S"), ("not", ("mem", "y", "S")))))
    witness = ("es", "S", 0, split)
    parity = ("ev", "x", ("and", ("edge", "x", "x"),
                               ("es", "S", 2, ("mem", "x", "S"))))
    direction = ("ev", "x", ("ev", "y", ("and", ("edge", "x", "y"),
                                         ("not", ("edge", "y", "x")),
                                         ("es", "S", 2, ("and", ("mem", "x", "S"),
                                                             ("not", ("mem", "y", "S")))))))
    nested = ("es", "S", 3, ("not", ("es", "T", 2,
              ("ev", "x", ("and", ("mem", "x", "S"), ("mem", "x", "T"))))))
    shadow = ("es", "S", 0, ("and", ("es", "S", 2, split),
                                  ("not", split)))
    checked = coherent_subsets = 0
    instances = [p for n in range(3) for p in digraphs(n, True)]
    instances += [(3, a) for _, a in digraphs(3, False)]
    for n, arcs in instances:
        adj = encode(n, arcs)
        model = n, arcs, adj, decode(adj)
        for u in subsets(3*n):
            assert coherent(adj, u) == (u == lift(restrict(u)))
            coherent_subsets += 1
        for f in (witness, parity, direction, nested, shadow, ("not", direction)):
            assert evaluate(f, model, "source") == evaluate(f, model, "target")
            checked += 1

    empty2 = encode(2, set())
    model = 2, set(), empty2, decode(empty2)
    assert not evaluate(witness, model, "source")
    assert not evaluate(witness, model, "target")
    assert evaluate(witness, model, "no_guard")
    assert not coherent(empty2, frozenset({0}))
    asym = {(0, 1)}
    assert decode(encode(2, asym)) == asym != {(1, 0)}
    print(f"total graphs={graphs}, coherent cuts={cuts}, arbitrary sets={coherent_subsets}")
    print(f"source/target formula comparisons={checked}")
    print("mutation witnesses: dropped diversity guard, split fibre, transposed arc")
    print("PASS")


if __name__ == "__main__":
    main()
