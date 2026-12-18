"""Exercise the simultaneous choices, including interacting requests."""
from itertools import combinations, product
from geometry import S, need, meet, rim, side


def partitions(vertices):
    """Matchings with singletons. A pair marks two opposing requests."""
    if not vertices:
        yield []
        return
    i, *others = vertices
    for z in partitions(others):
        yield [(i,)] + z
    for j in others:
        for z in partitions([v for v in others if v != j]):
            yield [(i, j)] + z


def schedule():
    # The pair constraints for conflicting free faces also form a matching.
    # Enumerate matchings on the full marks, before dropping a mark for
    # every double domain with opposite parities.
    checked = 0
    for n in range(1, 5):
        cases = [[frozenset(x) for x in z if len(x) == 2]
                 for z in partitions(list(range(n)))]
        for doubles, conflicts, forbidden in product(cases, repeat=3):
            fixed = set().union(*doubles)
            ok = False
            for omit in product(*(sorted(d) for d in doubles)):
                required = [c for c in conflicts if c.isdisjoint(omit)]
                for switches in product(*(sorted(c-fixed) for c in required)):
                    if all(not e <= set(switches) for e in forbidden):
                        ok = True
                        break
                if ok:
                    break
            need(ok, "schedule")
            checked += 1
    return checked


def independent(family):
    return not any(meet(a, b) for a, b in combinations(family, 2))


def cyclic_rows(core, order):
    v = list(order)
    need(len(v) % 2 == 0 and len(v) >= 4 and len(set(v)) == len(v), "rim")
    need(len(set(core)) == 2 and not set(core) & set(v), "core")
    return [S(core) | {a, b} for a, b in zip(v, v[1:]+v[:1])]


def paths():
    # All placements of one or two active marks, up to 24 vertices.
    # Try both directions, both apices and all allowed switches.
    count = 0
    for n in range(4, 25, 2):
        positions = [0] + list(range(3, n-2))
        for d in positions:
            sites = (0,) if d == 0 else (0, d)
            y = S([n, n+1, 0, d or n+2])
            for sign in (-1, 1):
                for apex in product(range(2), repeat=len(sites)):
                    for switches in product(range(2), repeat=len(sites)):
                        if d % 2:
                            if sum(switches) != 1:
                                continue
                            drop = set(sites)
                            extra = [side(n, i, a) for i, a, b in zip(sites, apex, switches) if b]
                        else:
                            drop = {j for i in sites for j in (i, (i+sign) % n)}
                            extra = [side(n, (i+b*sign) % n, a ^ b)
                                     for i, a, b in zip(sites, apex, switches)]
                        start = next(iter(drop))
                        chosen = []
                        rows = rim(n)
                        for j in range(1, n):
                            x = (start+j) % n
                            if x in drop:
                                continue
                            need((x+1) % n not in drop, "path parity")
                            chosen.append(rows[x])
                            drop.add((x+1) % n)
                        need(len(chosen+extra) == n//2, "path count")
                        need(independent(chosen+extra+[y]), "local packing")
                        count += 1
    return count


def collision():
    # Four requests on Y = {0,1,2,3}, on two helpers. One of the four
    # ways of resolving the two opposing pairs is obstructed.
    y = S(range(4))
    apices = (2, 0, 0, 2)
    switches = (1, 2, 3, 0)
    centres = (3, 3, 1, 1)
    h = (4, 5, 6, 7)
    l = (8, 9, 10, 11)
    z = (12, 13, 12, 14)
    domains, choices = [], []
    for i, (a, b, u) in enumerate(zip(apices, switches, centres)):
        v = (u, h[i], z[i], 20+2*i, 21+2*i, l[i])
        domains.append(cyclic_rows({a, b}, v))
        choices.append([S((a, u, h[i], l[i])), S((b, u, h[i], z[i]))])
    for i in (0, 2):
        w = 30+10*i
        v = (z[i], centres[i], z[i+1], w, w+1, apices[i], l[i], w+2,
             apices[i+1], l[i+1], w+3, w+4)
        domains.append(cyclic_rows(h[i:i+2], v))
    need(all(not meet(p, q) for g, j in combinations(domains, 2)
             for p in g for q in j), "separate")
    for i, pair in enumerate(choices):
        for b, t in enumerate(pair):
            contacts = [(j, d) for j, g in enumerate(domains) if j != i
                        for d, e in enumerate(g) if meet(t, e)]
            need(contacts == [(4+i//2, (5, 8)[i % 2] if b == 0 else i % 2)], "helper")
    winners = []
    for how in product(range(2), repeat=4):
        for orient in product(range(2), repeat=2):
            picked = [y]
            for i, b in enumerate(how):
                picked.extend([choices[i][b], domains[i][2], domains[i][4]])
            for i, b in enumerate(orient):
                picked.extend(domains[i+4][b::2])
            if independent(picked):
                need(len(picked) == 25, "gain")
                winners.append(how)
    need(len(winners) == 3 and (1, 0, 1, 0) not in winners, "switch conflict")
    return winners


if __name__ == "__main__":
    print("Schedules:", schedule())
    print("Path selections:", paths())
    print("Selections giving 25 instead of 24:", collision())
