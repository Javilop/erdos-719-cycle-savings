"""Independent rim controls via a maximum matching on the remaining edges."""
from itertools import combinations, product


def check(ok, reason):
    if not ok:
        raise ValueError(reason)


def free(p, q):
    return len(p & q) < 3


def path(flags):
    # Discard the last edge or use it and discard its immediate predecessor.
    prev, best = 0, 0
    for available in flags:
        prev, best = best, max(best, prev + int(available))
    return best


def capacity(n, trace, prescribed):
    """Maximum number of rows using all prescribed sides and only rim edges."""
    core = frozenset((n, n + 1))
    edges = [core | {i, (i + 1) % n} for i in range(n)]
    sides = [frozenset(((c - 1) % n, c, (c + 1) % n, n + bit)) for c, bit in prescribed]
    avoid = sides.copy()
    if trace:
        avoid.append(core | set(trace) | ({n + 2} if len(trace) == 1 else set()))
    if not all(free(p, q) for p, q in combinations(avoid, 2)):
        return None
    flags = [all(free(e, p) for p in avoid) for e in edges]
    # The edge wrapping from n-1 back to 0 can be used or dropped.
    best = path(flags[:-1])
    if flags[-1]:
        best = max(best, 1 + path(flags[1:-2]))
    if n <= 10:
        candidates = [e for e, ok in zip(edges, flags) if ok]
        brute = max(k for k in range(len(candidates)+1)
                    if any(all(free(e, f) for e, f in combinations(rows, 2))
                           for rows in combinations(candidates, k)))
        check(brute == best, "matching reference")
    return best + len(sides)


def positives(n):
    k = n // 2
    for i, a in product((0, 1), repeat=2):
        yield (0,), ((i, a),), k
    for d in range(3, n - 2):
        if d % 2:
            for c, a in product((0, d), (0, 1)):
                yield (0, d), ((c, a),), k
        else:
            for i, j, a, b in product((0, 1), repeat=4):
                yield (0, d), ((i, a), (d+j, b)), k
    for d in range(1, n, 2):
        for a, b in product((0, 1), repeat=2):
            if a != b or 1 < d < n - 1:
                yield (), ((0, a), (d, b)), k + 1


def main():
    passed = 0
    for n in (4, 6, 8, 10, 26, 42, 64):
        for trace, sides, target in positives(n):
            check(capacity(n, trace, sides) == target, (n, trace, sides))
            passed += 1
    # In each case even changing the edge matching cannot repair the request.
    failures = [
        (4, (), ((0,0), (1,0)), 3, "adjacent identical apex"),
        (4, (), ((0,0), (2,0)), 3, "square identical apex"),
        (8, (0,2), ((1,0), (2,1)), 4, "insufficient spacing"),
        (8, (0,3), ((1,0),), 4, "opposite parity switch"),
        (8, (0,4), ((1,0), (3,1)), 4, "inconsistent directions"),
        (8, (), ((0,0), (4,1)), 5, "even separation in augmentation"),
    ]
    for n, trace, sides, target, reason in failures:
        actual = capacity(n, trace, sides)
        check(actual is None or actual < target, reason)
    print(f"PASS {passed} matching comparisons, {len(failures)} impossible requests")


if __name__ == "__main__":
    main()
