"""An example with two simultaneous savings. Validate certificates
against actual four-sets, using no deduction of the paper for the optimum.
"""
from functools import lru_cache
from itertools import combinations, product
from choices import independent, cyclic_rows
from geometry import S, need, meet, subs, rim, side
from construct import solve


def max_independent(rows):
    # Forbid a row, or take it and forbid its entire closed neighbourhood.
    closed = [sum(1 << j for j, r in enumerate(rows) if meet(t, r)) for t in rows]

    @lru_cache(None)
    def opt(mask):
        if not mask:
            return 0
        i = (mask & -mask).bit_length() - 1
        return max(opt(mask ^ (1 << i)), 1 + opt(mask & ~closed[i]))

    return opt((1 << len(rows)) - 1)


def all_sides(core, rim, family):
    return [t for i, a in product(range(len(rim)), core)
            if (t := S([a, rim[i-1], rim[i], rim[(i+1) % len(rim)]])) in family]


def test_example():
    data = [('89', '01234567'), ('15', '207a46b38c')]
    domains = [cyclic_rows(*c) for c in data]
    sides = list(map(S, ['0178', '0129', '1238', '3458', '4569']))
    rows = sum(domains, []) + sides
    need(len(set(rows)) == 23 and independent(sides), "example size")
    need(all(not meet(r, t) for r, t in product(*domains)), "example separation")
    shadow = set(f for r in rows for f in subs(r, 3))
    ground = S().union(*rows)
    closure = {r for r in subs(ground, 4) if set(subs(r, 3)) <= shadow}
    need(closure == set(rows), "example closure")
    need(set(all_sides(*data[0], rows)) == set(sides), "first sides")
    need(not all_sides(*data[1], rows), "second sides")
    need(all(sum(meet(t, r) for r in domains[1]) == 1 for t in sides), "one hit")
    initial = {S(k + v) for k, w in data for v in w}
    need(not any(f <= t for t in sides for f in initial), "uncovered sides")
    m = max_independent(rows)
    need(m == 9, "maximum packing")
    packing = sum((g[::2] for g in domains), [])
    anchors = []
    for u, h in [('0', '1'), ('4', '5')]:
        need(h in data[1][0] and u not in data[1][0], "anchor")
        pair = [t for t in sides if u in t and h in t]
        need(len(pair) == 2, "side pair")
        ends = [i for t in pair for i, r in enumerate(domains[1]) if meet(t, r)]
        need(len(ends) == 2 and (ends[0]-ends[1]) % 2, "opposite")
        anchors.append(ends)
    final = initial - {S('890'), S('894')}
    cover = final | {t - S('89') for t in sides}
    need(len(cover) == 21, "price")
    return rows, packing, cover, anchors


def certificate(rows, packing, cover, m):
    need(all(t in rows for t in packing), "foreign row")
    need(independent(packing), "touch")
    need(len(packing) == m, "packing size")
    need(all(len(f) == 3 for f in cover), "face order")
    need(all(any(f <= t for f in cover) for t in rows), "uncovered")
    need(len(cover) <= 3*m, "excess")


def reject(label, fn):
    try:
        fn()
    except ValueError as exc:
        if str(exc) != label:
            raise
        print("Rejected:", label)
    else:
        raise RuntimeError("Missed mutation " + label)


def exercise(n, paired):
    options = [side(n, i, a) for i, a in product(range(n), range(2))]
    cycles = [((n, n+1), range(n))]
    pairs = [((1, 2, n+2), (0, 3))] if paired else []
    m = n//2 + len(pairs)
    base = rim(n) + [S(h) | {x} for h, ends in pairs for x in ends]
    count = [0, 0]
    for mask in range(1 << len(options)):
        rows = base + [r for i, r in enumerate(options) if mask >> i & 1]
        kind, out = solve(rows, cycles, pairs, force_savings=True)
        if kind == "cover":
            certificate(rows, base[::2], set(out), m)
            count[0] += 1
        else:
            need(set(out) <= set(rows) and len(out) == m+1 and independent(out),
                 "augmentation")
            count[1] += 1
    print("Rim, pair, covers, augmentations:", n, int(paired), *count)


def tests():
    for n, paired in product((4, 6), (False, True)):
        exercise(n, paired)
    rows, packing, cover, anchors = test_example()
    print("Example: rows, packing, price:", len(rows), len(packing), len(cover))
    print("Helper rim indices for the two savings:", anchors)
    certificate(rows, packing, cover, 9)
    data = [('89', '01234567'), ('15', '207a46b38c')]
    kind, paid = solve(rows, data, force_savings=True)
    need(kind == "cover" and len(paid) == 22, "automatic saving")
    certificate(rows, packing, set(paid), 9)
    mixed = rows + [S("123s"), S("123t")]
    kind, paid = solve(mixed, data, [("123", "st")], force_savings=True)
    need(kind == "cover" and max_independent(mixed) == 10, "mixed case")
    certificate(mixed, packing + [S("123s")], set(paid), 10)
    print("Mixed case: rows, packing, price:", len(mixed), 10, len(paid))
    extended = rows + [S("890d")]
    kind, more = solve(extended, data, force_savings=True)
    need(kind == "packing" and len(more) == 10 and set(more) <= set(extended)
         and independent(more), "automatic exchange")
    print("Automatic augmented packing:", len(more))
    reject("foreign row", lambda: certificate(rows, [S("ABCD")]+packing[1:], cover, 9))
    reject("touch", lambda: certificate(rows, [rows[1]]+packing[1:], cover, 9))
    reject("packing size", lambda: certificate(rows, packing[1:], cover, 9))
    reject("face order", lambda: certificate(rows, packing, cover | {S('89')}, 9))
    reject("uncovered", lambda: certificate(rows, packing, cover - {S('017')}, 9))
    extra = {f for r in rows for f in subs(r, 3)}
    reject("excess", lambda: certificate(rows, packing, cover | extra, 9))
    reject("rim", lambda: cyclic_rows("89", "01234"))
    reject("core", lambda: cyclic_rows("89", "012348"))


if __name__ == "__main__":
    tests()
