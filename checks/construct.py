"""Constructive alternative for the budget test in the paper.

Point names must be hashable. Rows, cores and faces denote sets.
Rims and the two tips of each paired domain are ordered sequences.
"""
from collections import deque
from itertools import combinations, product
from geometry import S, need, meet
from choices import independent, cyclic_rows


def first(s):
    return max(s, key=repr)


def face(t):
    return t - {first(t)}


def join_rows(ts):
    # Cover disjoint pairs of touching rows, then a possible last row.
    selected = {t & u for t, u in zip(ts[::2], ts[1::2])}
    if len(ts) % 2:
        selected.add(face(ts[-1]))
    return selected


def square_cover(core, table):
    a, b = [{j: t for (j, z), t in table.items() if z == p} for p in sorted(core, key=repr)]
    result = set()
    common = set(a) & set(b)
    if len(a) % 2 and len(b) % 2 and common:
        j = first(common)
        result.add(a.pop(j) & b.pop(j))
    return result | join_rows(list(a.values())) | join_rows(list(b.values()))


def ladder_cover(core, table):
    # Search for augmenting paths in the induced circular ladder.
    # Row intersections, not a hard-coded ladder, determine its edges.
    a = first(core)
    left = [t for (j, p), t in table.items() if j % 2 == int(p == a)]
    right = [t for t in table.values() if t not in left]
    graph = {t: [u for u in right if meet(t, u)] for t in left}
    matched = {}
    for start in left:
        todo, prev = deque([start]), {start: None}
        while todo:
            t = todo.popleft()
            end = None
            for u in graph[t]:
                if u in prev:
                    continue
                prev[u] = t
                if u not in matched:
                    end = u
                    break
                prev[matched[u]] = u
                todo.append(matched[u])
            if end is None:
                continue
            while end is not None:
                matched[end] = prev[end]
                end = prev[prev[end]]
            break
    used = set(matched) | set(matched.values())
    paid = {x & y for x, y in matched.items()}
    return paid | {face(t) for t in table.values() if t not in used}


def paths(rows, holes):
    # Pair all remaining vertices along paths. Edge i starts at i.
    n = len(rows)
    start = min(holes)
    skip = set(holes)
    keep = []
    for i in range(1, n):
        j = (start+i) % n
        if j not in skip:
            need((j+1) % n not in skip, "odd path")
            keep.append(rows[j])
            skip.add((j+1) % n)
    return keep


def try_complete(groups, replaced, extras):
    rows = list(extras)
    if not independent(rows):
        return None
    for i, g in enumerate(groups):
        if i in replaced:
            continue
        for sign in (0, 1):
            if all(not meet(t, r) for t in extras for r in g[sign::2]):
                rows.extend(g[sign::2])
                break
        else:
            return None
    return rows


def checked(family, m, kind, output):
    if kind == "packing":
        need(len(output) == m+1 and set(output) <= family and independent(output),
             "invalid packing")
    else:
        need(kind == "cover" and len(output) <= 3*m, "excess price")
        need(all(len(x) == 3 for x in output), "invalid face")
        need(all(any(x <= t for x in output) for t in family), "missed row")
    return kind, list(output)


def solve(members, cycles, pairs=(), *, force_savings=False):
    """Return a packing of size m+1 or a cover of price at most 3m.

    Accepts the local hypotheses of the budget corollary. Raises
    ValueError for unsupported data, not a verdict on the inequality.
    Set force_savings to withdraw once per over-budget cycle even if
    the baseline bill already fits. This is the corollary, not a search
    over all possible lists of marks under the more general theorem.
    """
    f = set(map(S, members))
    need(all(len(t) == 4 for t in f), "input size")
    cycles = [(S(k), list(w)) for k, w in cycles]
    pairs = [(S(h), list(x)) for h, x in pairs]
    groups = [cyclic_rows(k, w) for k, w in cycles]
    price = set()
    for h, ends in pairs:
        need(len(h) == 3 and len(ends) == len(set(ends)) == 2
             and not h & set(ends), "pair")
        groups.append([h | {x} for x in ends])
        price.add(h)
        price |= join_rows([(h-{a}) | set(ends) for a in sorted(h, key=repr)])
    need(all(t in f for g in groups for t in g), "absent row")
    need(all(not meet(t, r) for a, b in combinations(groups, 2)
             for t, r in product(a, b)), "groups touch")
    m = sum(len(g)//2 for g in groups)
    marks, initial = {}, set()
    for i, (k, w) in enumerate(cycles):
        n = len(w)
        initial.update(k | {x} for x in w)
        available = {}
        for j, p in product(range(n), sorted(k, key=repr)):
            t = S((p, w[j-1], w[j], w[(j+1) % n]))
            if t in f:
                available[j, p] = t
        cost = (square_cover if n == 4 else ladder_cover)(k, available)
        price |= cost
        if len(cost) <= n//2:
            continue
        ext = {t: [(b, d) for b, g in enumerate(groups) if b != i
                   for d, r in enumerate(g) if meet(t, r)]
               for t in available.values()}
        simple = [item for item in available.items() if len(ext[item[1]]) <= 1]
        for ((u, a), s), ((v, b), t) in combinations(simple, 2):
            if (u-v) % 2 == 0 or meet(s, t):
                continue
            keep = paths(groups[i], {u, v})
            aug = try_complete(groups, {i}, [s, t]+keep)
            if aug:
                return checked(f, m, "packing", aug)
            if (u-v) % n not in (1, n-1) or i in marks:
                continue
            (j, e), = ext[s]
            (l, d), = ext[t]
            need(a != b and j == l and (e-d) % 2, "opposite contacts")
            anchor = (cycles[j][0] if j < len(cycles) else pairs[j-len(cycles)][0])
            hit = anchor & s & t
            need(bool(hit & {w[u], w[v]}), "no anchor")
            if w[v] in hit:
                marks[i] = (u, v, s, t)
            else:
                marks[i] = (v, u, t, s)
        # When both adjacent centres lie in a paired core, either
        # shared centre appearing in both contact faces is suitable.
        need(i in marks and len(cost) <= n//2+1, "outside the budget test")
    if len(price | initial) > 3*m or force_savings:
        for i, (u, _, _, _) in marks.items():
            k, w = cycles[i]
            initial.remove(k | {w[u]})
    price |= initial
    for y in sorted(f, key=lambda t: sorted(map(repr, t))):
        if any(d <= y for d in price):
            continue
        active = {}
        for i, (u, v, s, t) in marks.items():
            k, w = cycles[i]
            if k | {w[u]} <= y:
                active[i] = ([s, t], paths(groups[i], {u, v}))
        need(len(active) <= 4, "number of marks")
        for selected in product(*(a[0] for a in active.values())):
            more = [y]+list(selected)+[t for _, part in active.values() for t in part]
            aug = try_complete(groups, active, more)
            if aug:
                return checked(f, m, "packing", aug)
        raise AssertionError("no simultaneous completion")
    return checked(f, m, "cover", price)
