"""Small certificate checker for the §13 argument in GUIDE-e9v95a-global.md.

Run with python3 -I -B certify13.py. Uses only Python's standard library.
It checks a 12-cover and the 32 side choices. No branch-and-bound solver.
"""
from itertools import combinations as choose, product
from collections import Counter


def check(ok, claim):
    if not ok:
        raise ValueError(claim)


def fmt(row):
    return "".join(sorted(row))


def rows(text):
    return {frozenset(r) for r in text.split()}


def touches(x, y):
    return len(x & y) >= 3


def indices(x, domain):
    return {i for i, t in enumerate(domain) if touches(x, t)}


def cycle(core, rim):
    return [frozenset(core + rim[i - 1] + r)
            for i, r in enumerate(rim[1:] + rim[:1], 1)]


def sides(core, rim):
    return {frozenset(a + rim[i - 1] + rim[i] + rim[(i + 1) % len(rim)])
            for a in core for i in range(len(rim))}


def faces(t):
    return {frozenset(x) for x in choose(t, 3)}


def link_triangles(v, excluded, universe, shadow):
    return {frozenset(t) for t in choose(universe - {v, excluded}, 3)
            if all(frozenset((v, a, b)) in shadow for a, b in choose(t, 2))}


def matching_number(domain, selected):
    # This operation only uses the 2**k edge subsets of ONE k-edge rim.
    available = [t for t in domain if all(not touches(t, s) for s in selected)]
    for size in range(len(domain) // 2, -1, -1):
        for matching in choose(available, size):
            if all(not touches(a, b) for a, b in choose(matching, 2)):
                return size
    raise AssertionError("The empty matching must exist")


def main():
    c_rim, d_rim = "01234567", "207a46b38c"
    C, D = cycle("89", c_rim), cycle("15", d_rim)
    S = dict(zip([0, 1, 2, 4, 5], map(frozenset, "0178 0129 1238 3458 4569".split())))
    F = set(C + D + list(S.values()))
    check(len(F) == 23 and all(len(r) == 4 for r in F), "family")
    check(all(not touches(a, b) for a, b in product(C, D)), "cross avoidance")
    check(F & sides("89", c_rim) == set(S.values()), "first rim sides")
    check(not F & sides("15", d_rim), "second rim sides")
    check(all(not touches(a, b) for a, b in choose(S.values(), 2)), "side avoidance")
    initial = {frozenset("89" + v) for v in c_rim} | {frozenset("15" + v) for v in d_rim}
    check({t for t in F if not initial & faces(t)} == set(S.values()), "residual")
    payments = (initial - rows("890 894")) | rows("017 012 123 345 456")
    check(len(payments) == 21 and all(payments & faces(t) for t in F), "21-cover")
    forbidden = {}
    for i, j, h in zip(S, [1, 0, 7, 7, 4], ["017", "012", "138", "358", "456"]):
        check(indices(S[i], C) == {(i - 1) % 8, i}, "blocks first cycle")
        check(indices(S[i], D) == {j} and fmt(S[i] & D[j]) == h, "helper face")
        forbidden[i] = j % 2
    failures = [(i, k) for i, k in choose(S, 2) if forbidden[i] != forbidden[k]]
    check(set(failures) == {tuple(sorted(pair))
                            for pair in product([0, 2, 4], [1, 5])}, "separation")
    print("Clause 2 failures by centre:", failures)
    multiplicity = Counter(face for t in F for face in faces(t))
    cover = rows("018 129 238 348 456 589 789 15b 158 125 157 15a")
    check(max(multiplicity.values()) == 2, "lower bound for tau")
    check(len(cover) == 12 and all(cover & faces(t) for t in F), "upper bound for tau")
    print("tau = 12. Face multiplicity histogram:", sorted(Counter(multiplicity.values()).items()))
    totals = Counter()
    for size in range(len(S) + 1):
        for centres in choose(S, size):
            selected = [S[i] for i in centres]
            c, d = (matching_number(domain, selected) for domain in (C, D))
            a = sum(i % 2 == 0 for i in centres)
            b = size - a
            check(c <= 4 - max(a, b) and d <= 5, "elementary matching bounds")
            if min(a, b):
                check(d <= 4, "opposite helper parities")
            if min(a, b) == 2:
                check(d <= 3 if 0 in centres else c <= 1, "two of each parity")
            totals[size + c + d] += 1
    check(sum(totals.values()) == 32 and max(totals) == 9, "nu")
    print("nu = 9. Optimal packing size per chosen side subset:", sorted(totals.items()))
    points = frozenset().union(*F)
    shadow = set(multiplicity)
    check(link_triangles("9", "8", points, shadow) == rows("012 456"), "link of 9")
    check(link_triangles("8", "9", points, shadow) == rows("017 123 345 135 15c"), "link of 8")
    cliques = {frozenset(t) for t in choose(points, 4) if faces(t) <= shadow}
    check(cliques == F, "tetrahedron closure")
    P = rows("123s 123t")
    check(all(not touches(p, t) for p, t in product(P, C + D)), "mixed domains")
    check(all({i for i in S if touches(p, S[i])} == {2} for p in P), "mixed contacts")
    print("23 tetrahedra. Mixed pair avoids all domain rows and touches only S_2.")


if __name__ == "__main__":
    main()
