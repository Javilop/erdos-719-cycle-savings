"""Direct checks of the local contacts. No graph library is required."""
from itertools import combinations, product

S = frozenset


def need(ok, name):
    if not ok:
        raise ValueError(name)


def subs(t, k):
    return [S(x) for x in combinations(sorted(t), k)]


def meet(t, r):
    return len(t & r) >= 3


def rim(n):
    k = S([n, n+1])
    return [k | {i, (i+1) % n} for i in range(n)]


def side(n, i, bit):
    return S([n+bit, (i-1) % n, i, (i+1) % n])


def opposite_contacts():
    # The six local points are 0,1,2,3 and the two apices 4,5.
    # A row touching either side adds at most one further point.
    # Keep only three rim edges, so this also tests the open segment.
    source = rim(4)[:3]
    sides = [side(4, 1, 0), side(4, 2, 1)]
    candidates = [t for t in subs(range(8), 4) if not any(meet(t, r) for r in source)]
    left, right = [[t for t in candidates
                    if meet(t, sides[b]) and not meet(t, sides[1-b])] for b in (0, 1)]
    pair_count = cycle_count = 0
    anchors = [0, 0]
    for p, q in product(left, right):
        used = (p & sides[0], q & sides[1])
        common = p & q
        if len(common) == 3:
            pair_count += 1
        found = False
        for core in subs(common, 2):
            if any(len(core & f) != 1 for f in used):
                continue
            found = True
            cycle_count += 1
            shared = core & used[0] & used[1]
            need(len(shared) == 1 and shared <= {1, 2}, "adjacent anchor")
            a = next(iter(shared)) - 1
            need(used[a] == sides[a] - {4+a}, "anchor face")
            anchors[a] += 1
        if len(common) == 3:
            need(found, "paired helper")
    need(min(pair_count, cycle_count, *anchors) > 0, "contact sample")
    return pair_count, cycle_count, anchors


def columns(n, size):
    # Independent sides of size 'size' in the circular ladder.
    for sites in combinations(range(n), size):
        for bits in product(range(2), repeat=size):
            if any(a == b and (j-i) % n in (1, n-1)
                   for (i, a), (j, b) in combinations(zip(sites, bits), 2)):
                continue
            yield list(zip(sites, bits))


def overfull(n):
    # Necessary constraints on the same helper for k+2 independent
    # sides. Each represented rim edge has its prescribed matching sign.
    # The opposite-parity classes need not give all edges of a cycle.
    cases = covers = trails = 0
    base = rim(n)
    # Compute each external neighbourhood once.
    pool = {}
    for i, a in product(range(n), range(2)):
        t = side(n, i, a)
        pool[t] = {r for r in subs(range(n+4), 4)
                   if meet(t, r) and not any(meet(r, b) for b in base)}
    for pattern in columns(n, n//2 + 2):
        cases += 1
        ts = [side(n, i, a) for i, a in pattern]
        need(all(not meet(t, z) for t, z in combinations(ts, 2)), "independence")
        for core in subs(range(n), 2):
            if not all(len(t & core) == 1 for t in ts):
                continue
            covers += 1
            opts = []
            for t, (i, a) in zip(ts, pattern):
                choices = []
                for f in subs(t, 3):
                    if len(f & core) != 1 or any(f <= r for r in base):
                        continue
                    r = core | f
                    if any(meet(r, b) for b in base):
                        continue
                    choices.append((i % 2, f-core))
                opts.append(choices)
            for ass in product(*opts):
                trails += 1
                need(any((s == t and e != f and e & f) or (s != t and e == f)
                         for (s, e), (t, f) in combinations(ass, 2)), "cycle helper")
        # A paired helper needs a single row on each parity.
        options = []
        for b in (0, 1):
            choices = set.intersection(*(pool[t] for t, (i, _) in zip(ts, pattern)
                                         if i % 2 == b))
            choices.difference_update(*(pool[t] for t, (i, _) in zip(ts, pattern)
                                        if i % 2 != b))
            options.append(choices)
        need(not any(meet(x, y) for x, y in product(*options)), "pair helper")
    return cases, covers, trails


def square():
    base = rim(4)
    # The forbidden pattern is A at both even centres, B at both odd.
    x = [side(4, i, i % 2) for i in range(4)]
    opts = [[r for r in subs(range(8), 4) if not any(meet(r, j) for j in base)
             and all(meet(r, t) == (i % 2 == b) for i, t in enumerate(x))] for b in (0, 1)]
    need(not any(meet(p, q) for p, q in product(*opts)), "square pair")
    for core in subs(range(8), 2):
        if not all(len(core & t) == 1 for t in x):
            continue
        need(not all(core & {i, (i+1) % 4} for i in range(4)), "square cycle")
    pairs = [S(((0, a), (1, b))) for a, b in ((0, 1), (1, 0))]
    count = [0]*4
    for mask in range(256):
        a, b = [S(i for i in range(4) if mask >> (4*j+i) & 1) for j in (0, 1)]
        if any(all({z, z+2} <= (a if y == 0 else b) for y, z in p) for p in pairs):
            continue
        price = (len(a)+1)//2 + (len(b)+1)//2
        if len(a) % 2 and len(b) % 2 and a & b:
            price -= 1
        need(price <= 3, "square price")
        if price == 3:
            need(any((i-j) % 2 for i, j in product(a, b)), "square neighbours")
        count[price] += 1
    return count


if __name__ == "__main__":
    print("Paired contacts, cyclic contacts, anchors:", opposite_contacts())
    print("Square patterns by price:", square())
    for n in (6, 8, 10, 12):
        print("Length, patterns, cores, assignments:", n, *overfull(n))
