# Restoring a packing on a cycle

[Article](../paper.pdf) · 22 December 2026. For all k ≥ 2, the [formal proof](Rims.lean) constructs the choices in Section 7 on a rim of length 2k. It also checks the side contact criterion and the k+1 augmentation in Sections 3 and 9. The step from local choices to a simultaneous cover across cycles remains a written argument.

## Lean interface

A CycleSavings.Rim has 2k distinct point labels in an arbitrary ambient type and a disjoint core of size two. It stores a label function on the natural numbers with injectivity and disjointness required only below 2k. Each side and edge is an actual finite set of points. The cycle includes the last-to-first adjacency in both endpoint neighborhoods. The edge constructions only need the consecutive edges of the cut-open path.

Trace Y A means that the points of the rim lying in Y have precisely the indices in A. Restores A E n gives a packing with exactly n four-sets containing every prescribed side in E. Each other member is an edge row. The same packing avoids every Y with trace A. In the applications, the selected sides and the domain rows already belong to the family.

| Declaration under CycleSavings.Rim | Result |
|---|---|
| edgeSide | An edge not incident to the side's centre avoids that side, including at the seam. |
| one | With active site 0, either centre 0 or 1 restores k rows. |
| sameParity | With active sites 0,d at even separation and the required gaps, choose the default or switch independently at both sites. Every such pair restores k. |
| oppositeParity | With odd separation and the required gaps, either site's default restores k. |
| allRims | Derives these alternatives using a four-set containing the core, its actual trace, the active site 0 and the spacing condition. In particular the bound on the number of active sites is derived. |
| sideContact | For distinct centres 0,d the two sides avoid one another exactly when the apices differ or the centres are nonadjacent on a rim of length at least six. |
| augment | Two avoiding sides at odd separation give k+1 rows on this rim. |
| adjacent | In particular, adjacent centres with different apices give k+1, including on a square. |

Number the first active site 0. Orient the numbering forward toward a required switch, using the common direction for two sites of the same parity. This relabelling is the written interface to §7. The formal theorem admits arbitrary core apices for the chosen sides, including both choices used in §7. In §§3 and 9 the augmentation uses the empty trace since no candidate avoidance is needed.

The proof constructs the edge starts as increasing arithmetic progressions with at most one jump. It proves separation, eligibility, the exact cardinality and all internal intersection bounds before inserting prescribed sides. Cross-domain scheduling, helper geometry, global cost and running time are outside these declarations.

## Reproduction

Run in this directory with Lean 4.36.0 and Python 3.10 or later.

```sh
python3 -B controls.py
lake exe cache get Mathlib.Data.Finset.Card
lake build
bash ci/check.sh
```

The Python check maximizes the number of usable edge rows by a cycle matching recurrence after fixing the sides. It also checks this recurrence by direct subset search through length ten. The 1,544 tests cover lengths 4, 6, 8, 10, 26, 42 and 64. Six relaxed requests fail even allowing a different matching of edge rows. None of these examples is a counterexample to the paper.

The formal check inspects the axioms of 8 declarations in `CycleSavings.Rim`, reruns the original source, requires rejection of 4 changed conclusions and performs a fresh kernel replay. A rejected edit shows the original proof no longer establishes the modified statement.
