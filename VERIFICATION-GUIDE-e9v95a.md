# Cycle savings: checking the written proofs, the running time and the Section 13 comparison

Repository `Javilop/erdos-719-cycle-savings`. Reviewed commit `eb7a2f644fa45eabe186758b8d8af6de4bb7f09c` (18 Dec). Current head `8aab50cdeb4f8ecf457a7b61fe6d9bca11a9d35f` (22 Dec). `paper.tex` and `paper.pdf` are byte-identical at the two commits. The head only adds `formal/` (Lean), a workflow, and README and citation edits. EPAD row [e9v95a](https://erdosproblemaday.com/submission/e9v95a).

The 19 December review (verdict UNVERIFIED, unchanged on 20 December) lists three things it did not check: "The proofs in Sections 3–12, the running-time claim, and the claim that the Section 13 example fails mkt2re's separation condition." It also says "The repository has no Lean", which was true at eb7a2f6 but not since 8aab50c.

This guide checks the three items. Paper line numbers refer to `paper.tex`.

- **Proofs (§§3–12).** Read line by line. We found no false step. Seven steps are terse and are filled in below in one to four sentences. Four of them need an added sentence in the paper. None needs a new idea (§3). Lean covers the restoration on one rim (§7) and three local facts (§2).
- **Running time.** Correct. With the paper's own steps the construction runs in O(f + m³) ⊆ O(f³) (§4).
- **Section 13.** The claim is true. On the displayed data, clause 2 of mkt2re's separation condition fails for six pairs of singles (§5). But on this family the trivial count already gives τ ≤ 3ν (τ = 12, 3ν = 27). So the example separates the two sets of hypotheses. It does not show a family where the saving is needed.

## 1. The claims

**Setting (L85–104).** A family F of distinct four-sets (rows) carries a packing of size m made of domains whose rows avoid one another:

- **cycles:** a core K_i = {A, B} and a rim of 2k_i ≥ 4 points, with rows K_i ∪ uv on rim edges and the alternate edges as the two options;
- **pairs:** H + x and H + y.

A *side* of cycle i is a row A x u h of F with x, u, h consecutive on the rim and A ∈ K_i. A side is *simple* if it touches at most one row of all other domains together. c_i is the minimum number of faces covering the sides of cycle i.

**Theorem 1 (L106–119).** At each cycle with c_i > k_i, assume that (1) all its sides are simple, or (2) c_i = k_i + 1 and two simple sides have adjacent centres and different apices. Then one constructs, in polynomial time from the explicit input, a packing of size m + 1 or a cover by at most 3m faces.

**Theorem 2 (L211–242).** B is the set of all sides and all pair blockers. Choose marks: *fixed* marks (a side with no outside contact) or *flexible* marks (two adjacent simple sides with opposite contacts in one helper). On each rim, marked points must be at cyclic distance at least 3, and same-parity flexible marks must point the same way. Then either there is a packing of size m + 1, or every member of F∖B contains an unmarked initial face. Hence, if m = ν, τ ≤ 2m_c − |R| + τ(B). Repeated helpers and several marks per cycle are allowed.

## 2. What Lean covers (8aab50c), and our rebuild

`formal/Rims.lean` (483 lines, imports only `Mathlib.Data.Finset.Card`) works on a single rim of length 2k, for every k ≥ 2, with arbitrary point labels.

| Declaration | Paper step | Content |
|---|---|---|
| `one` | §7, one mark (L293–296) | With active site 0, the side at centre 0 or 1, with either apex, extends to k rows avoiding every Y with trace {0}. |
| `sameParity` | §7, same parity (L298–306) | Active sites 0 and d (even, 4 ≤ d ≤ 2k − 4), forward orientation. Default or switch is chosen independently at both sites. k rows. |
| `oppositeParity` | §7, opposite parity (L308–313) | Odd d, 3 ≤ d ≤ 2k − 3. A default at either site gives k rows. |
| `allRims` | §6 (L284–286), §7 | From a four-set Y containing the core, with its actual trace and the gap condition, it derives "at most two active sites" and the alternatives above. |
| `sideContact` | §9 (L376–379), §11 (L460–462) | Two sides at distinct centres avoid each other iff their apices differ, or the rim has length ≥ 6 and the centres are not adjacent. |
| `augment`, `adjacent` | §3 (L141–146), §9 (L397–400) | Two avoiding sides at odd separation give k + 1 rows, including on the square. |
| `edgeSide` | §7 | An edge row avoids every side whose centre it misses. |

Not covered by Lean:

- everything that involves more than one rim: membership in F, simplicity, helpers, §3 and §4, the cross-domain claims of §6, the end of §7 (L315–319), §8, §§9–12 beyond `sideContact`, the global count and the running time;
- the orientation relabelling (README: "the written interface to §7").

**Local rebuild, 25 December 2026.** macOS arm64, Lean 4.36.0, Mathlib at exactly `fc4f59e577fe` (the manifest revision), and all eight dependency revisions matching `formal/lake-manifest.json`. Nothing was downloaded.

- `shasum -a 256 -c SHA256SUMS`: all OK.
- `Rims.lean` compiled with `-DwarningAsError=true -s65536` in 11 s.
- We ran `formal/verify.py` unchanged, after reading it:
  - 8 axiom reports, each exactly `propext, Classical.choice, Quot.sound`;
  - the unmodified source passed;
  - 4 altered conclusions were rejected (`one` with k+1 rows, `sideContact` with `a = b`, `adjacent` with k+2, `allRims` with the active site erased).
- `leanchecker -v --fresh Rims`: "replaying Rims with --fresh", passed.
- A grep finds no `sorry`, `admit`, `native_decide`, `implemented_by`, `extern`, `unsafe`, `opaque` or `axiom` declaration.
- Public run [51202688309](https://github.com/Javilop/erdos-719-cycle-savings/actions/runs/51202688309) at 8aab50c prints the same 8 reports, 4 rejections and fresh replay.

We also reran the repository's Python, after reading it:

- `formal/controls.py`: "PASS 1544 matching comparisons, 6 impossible requests";
- `checks/verify.py`: "PASS. Matched the archived results", including 8 rejected mutations.

## 3. Sections 3–12, step by step

"Fill" gives the sentences the text leaves out. Our numerical checks of the local claims are in §6.

| # | Step | Lines | Verdict | Fill, or the reason it holds |
|---|---|---|---|---|
| 1 | Any choice of options gives a packing of size m | 85–97 | correct | Rows on disjoint edges share only K_i. Different domains avoid by hypothesis. |
| 2 | A cycle blocker with no initial face is a side | 127–132 | correct, terse | Let T touch K+e (option 0) and K+e′ (option 1). If T ⊇ K, T contains an initial face. If T ∩ K = ∅, then \|T ∩ (K+e)\| ≤ 2. So T = {A} ∪ e ∪ e′ with \|e ∪ e′\| = 3, which makes e and e′ consecutive. As a member of F, T is a side. |
| 3 | Pair blockers cost 3 faces | 134–138 | correct | The faces H, h₁xy and h₂xy cover every four-set containing H and the three sets {hₐ, h_b, x, y}. |
| 4 | Adjacent sides with different apices give k+1 rows on the cycle | 141–146 | correct; **Lean** `adjacent` | — |
| 5 | A failed test forces a helper with opposite contacts | 148–152 | correct, terse | Some domain j has a row touching one of the two sides in each option. A simple side touches at most one outside row, so the two witnesses are different sides, each with that single contact. |
| 6 | Contact faces; one K-point per contact; A, B ∉ K; a common anchor h ∈ {y, z} in K | 172–209 | correct | Two faces of each side lie in source rows, so the contact is through one of the other two. Two K-points in a contact face would give an initial face of the helper, lying in two helper rows. The eliminations at L194–202 are complete: Axzw ⊇ Azw, Bxyw ⊇ Bxy, ABxz ⊇ ABx and Ayzw ⊇ Ayz each touch a source row. |
| 7 | Paired helper: auxiliary K | 185–190 | correct; **one sentence missing** | If both contact faces meet H in the same pair, that pair is {y, z}. Then H = {y, z, w}, both centres lie in H, K can be {y, w} or {z, w}, and either centre can serve as the anchor. The proof only needs one fixed choice per mark. **Fill:** "a flexible mark records its anchor, and hence its orientation, once." |
| 8 | Set-up: at most 4 active marks, at most 2 per cycle; unaffected domains avoid Y | 245–251 | correct | Active faces are distinct triples of the four-set Y. An unaffected cycle has no initial face in Y, and Y is not a side, so step 2 applies. |
| 9 | Neighbours and distance-2 points of active points lie outside Y; neighbour sets are disjoint | 254–260 | correct | Same rim: marks at distance ≥ 3. Different domains: b + v and b′ + v would share v and b ∩ b′. |
| 10 | Active helpers avoid Y; at most 2 requests per helper | 262–277 | correct | A helper row touching Y would contain three points of Y plus h ∉ Y, hence two points of b, and it would touch b + h. Anchors are distinct neighbours. Three anchors in a paired H would force H ∩ Y = ∅, and three disjoint neighbour pairs inside H. |
| 11 | Each choice meets Y in two points; on an affected rim, a row touches Y iff its edge holds an active point | 279–286 | correct; Lean (`Trace` in `one`, `sameParity`, `oppositeParity`) | — |
| 12 | k_i rows on each affected cycle (three cases) | 288–313 | correct; **Lean** `one`, `sameParity`, `oppositeParity`, `allRims` | — |
| 13 | Two cycles with the opposite-parity operation: defaults with distinct helpers | 315–319 | correct, terse | **Fill:** fix a default a in the first cycle. If both defaults of the second cycle used the helper of a, that helper would receive three requests, contradicting step 10. |
| 14 | Switch scheduling; sides of different cycles avoid each other | 326–366 | correct, terse | **Fill 1 (L336):** a free face is not in the side's own rows either. xuh contains three rim points. Axh would need x and h adjacent, but they are at distance 2, even on the square. **Fill 2 (L352–355):** "a given switched face can occur at most twice" means at most two marks share the same potential switched free face, because their active faces are distinct triples of Y through one pair. So among four marks, the second switch can always avoid the first one's face, and switches never cascade. Two sides of the same cycle avoid each other by step 12. |
| 15 | Rims ≥ 6: cost = maximum independent set | 375–389 | correct; Lean `sideContact` | A face lies in at most two sides (three would form a triangle in a bipartite graph), so c = #sides − ν(contact graph) = α by Kőnig and Gallai. |
| 16 | c > k: all of I on one helper, option by parity; flexible mark | 391–407 | correct | Same as step 5, for each pair at opposite parity. The algorithm must run all O(c²) tests. Some test succeeds whenever c ≥ k + 2. |
| 17 | Paired helper: c ≤ k + 1 | 412–426 | correct | On rims ≥ 8, two of three same-parity centres are at distance ≥ 4, so their sides share ≤ 1 point. On rim 6: P = A + the three opposite centres, and an opposite side meets P in one point. |
| 18 | Cyclic helper: K avoids the apices; one K-point per rim triple; c ≤ 6 | 428–434 | correct; **two sentences missing** | **Fill 1:** §4 gives A, B ∉ K for an adjacent pair with different apices. I contains such a pair (L394–395), and its apices are both points of K_i, so K ∩ K_i = ∅. **Fill 2:** each contact face holds exactly one K-point, which is not an apex, so it lies in the rim triple. If the triple held both K-points, the contact face would contain K and be an initial face of the helper. |
| 19 | Distances 1–3 between the K-points | 436–443 | correct | Distance 1: two centres have exactly one K-point in their triple. Distance 2: four. Distance 3 forbids both inner centres of each length-3 arc, by the adjacency rule. That gives c ≤ 4 on rim 6 and c ≤ 5 on rim 8. |
| 20 | Rim 8, K = {0, 4}: the A2 / A6 contradiction | 446–457 | correct | The six centres 7, 0, 1, 3, 4, 5 are forced, with anchors 0 and 4. The edges for 1 and 3 lie in {12, A2} and {23, A′2}. Being equal, they are A2 with a common apex A. Adjacency then gives apex A at 7 and 5, so their edge is A6, which meets A2 in the same matching. |
| 21 | Square: cost formula; c > 2 gives an adjacent pair with different apices | 459–476 | correct | Same-apex sides pairwise touch. Different apices touch only at a common centre. The formula is checked exhaustively in §6. |
| 22 | Square: c ≥ 4 gives the pattern; no helper | 478–502 | correct, terse | **Fill:** cost ≥ 4 needs a + b ≥ 7, or a = b = 3 with no common centre. The latter is impossible, since two 3-subsets of 4 centres meet. So one class has all four centres and the other at least three. |
| 23 | Global count | 504–515 | correct | Per cycle: 2k_i − [marked] + c_i ≤ 3k_i, since c_i ≤ k_i, or c_i = k_i + 1 with one mark. Per pair: 3. An uncovered row is not in B and has no unmarked initial face, so Theorem 2's construction applies to it. |

Notation: the pair tips x, y (L91) are reused as rim points in §4 (L173), and L476 says "next page". Both are harmless.

Two remarks on scope:

1. **Theorem 2 does not use the paper's Theorem 1 hypotheses.** It needs only the definitions of marks. Its proof uses steps 6–14.
2. **Theorem 1 needs steps 2–23.** The global count (step 23) uses one mark per over-budget cycle, so the multi-mark parts of steps 13–14 are needed only for Theorem 2 in general.

## 4. Running time (L563–574)

**Input.** The list F of f rows and the domain data (cores, rims in cyclic order, pairs). Every option row is in F, so 2m ≤ f. Rows are compared as sets of four labels, and a hash set of F is built in O(f).

| Step | Work | Cost |
|---|---|---|
| Validate the domains | rows in F; rows of different domains avoid | O(f + m²) |
| Sides | 4k_i candidates per cycle, membership in F | O(m) |
| Outside contacts and simplicity | each side against every domain row | O(m²) |
| c_i and a maximum independent set I | Rim ≥ 6: matching on the contact graph (≤ 4k_i vertices, degree ≤ 3), then Kőnig. Square: the formula. | O(k_i²) per cycle, O(m²) in total |
| Hypothesis check | condition (1) or (2), by scanning the sides | O(m) |
| Tests (§§3, 9, 11) | ≤ C(c_i, 2) ≤ 2k_i² pairs per cycle (≤ 8 on a square). Each builds k_i + 1 rows and checks two options of every other domain against two sides. | O(k_i² · m) per cycle, O(m³) in total |
| Flexible mark | contact rows and anchor read off a failed adjacent test | O(1) |
| Cover | unmarked initial faces, the side covers, 3 faces per pair | ≤ 3m faces |
| Scan for an uncovered row | 4 faces per row, looked up in a hash set | O(f) |
| Augmentation (Theorem 2) | ≤ 4 active marks; §7 matchings O(k_i); the §8 rule O(1); one option per domain avoiding Y and ≤ 4 sides | O(m), plus O(m²) to verify the output |

The total is **O(f + m³) ⊆ O(f³)**, and O(f⁴) with list scans instead of hashing. This is polynomial, as claimed. As the paper says, nothing requires deciding whether m = ν.

Remarks on L563–574:

- **"At most 2⁴ trials" (L570–572)** is a valid alternative to the §8 rule when each cycle has one mark. After the sides are fixed, every remaining domain needs an option avoiding Y and those sides. Simple sides touch only their own helper rows, so these conditions are independent across domains, and Theorem 2 guarantees that one of the 16 combinations works. The explicit rule of §8 avoids the search altogether.
- **Several marks per cycle (Theorem 2 in general).** The rule of §§7–8 is explicit and constant-size once the ≤ 4 active marks are known, so it is polynomial too. L566–573 do not say this. It is worth one sentence.

## 5. Section 13, and the separation test of mkt2re

### 5.1 The numbers of Section 13

Our own script (`ex13.py`) reproduces every number:

- **The family.** 23 distinct rows. The two cycles avoid each other row by row.
- **The sides.** The five extra rows are exactly the sides of the first rim, at centres 0, 1, 2, 4, 5 with apices 8, 9, 8, 8, 9. The second cycle has no sides.
- **Contacts.** Each side has one outside contact, at helper edges 1, 0, 7, 7, 4. The sides avoid one another and contain no initial face. c₁ = 5 > k₁ = 4.
- **Packing and closure.** ν = 9 by exact branching. The face shadow has exactly these 23 tetrahedra.
- **Marks.**
  - At 0: contact faces 017 and 012, anchor 1, helper edges 1 and 0 (opposite parity).
  - At 4: contact faces 358 and 456, anchor 5, helper edges 7 and 4.
  - Both anchors lie in the helper core 15. The marks are at distance 4 and point the same way.
- **Cover.** 16 unmarked initial faces plus 5 rim triples give 21 faces covering all 23 rows. This is the Theorem 2 bound 2m_c − |R| + τ(B) = 18 − 2 + 5.
- **Mixed case.** With 123s and 123t added, ν = 10. The side 1238 has three outside contacts, the four marked sides remain simple, and condition (2) holds at the first cycle.

### 5.2 The separation condition of mkt2re

The cited paper is `Javilop/erdos-719-matching-domains` at `5fadf2577bcef640d4675dd746f6d9096b46ceb2` (`paper.tex`, Section 2, L104–145). Its notions:

- **Domain.** A core K_i, a graph G_i and a list of matchings, the options.
- **Initial payments.** K_i + v for every endpoint v of the chosen matchings.
- **𝓡.** The members still uncovered.
- **Blocks.** A member blocks i if it touches a row in every option of i.
- **Single, double.** A member of 𝓡 that blocks one domain is a single, two domains a double. Doubles join domains into components.
- **Separation, in each component C:**
  1. every single of C avoids all rows of the other domains in C;
  2. for any two mutually avoiding singles of C and each domain outside C, some option of that domain avoids both singles.

The data of Section 13 fit this format: each cycle is a matching domain with its two alternating options. Every rim point is matched in either option, so the initial payments are all 18 initial faces. Then:

- 𝓡 consists of the five sides.
- Each side blocks the first cycle, since it touches both rows at its centre. It touches exactly one row of the second cycle, so it does not block it. All five are singles, and there are no doubles.
- The components are {cycle 1} and {cycle 2}. Clause 1 holds trivially.
- **Clause 2 fails** for six pairs of mutually avoiding singles, with cycle 2 as the outside domain: (0178, 0129), (0178, 4569), (0129, 1238), (0129, 3458), (1238, 4569), (3458, 4569). For the first pair: 0178 touches the row on edge 1 and 0129 the row on edge 0. These edges lie in opposite options, so no option of cycle 2 avoids both.

The claim at L576–586 and in the README is therefore correct. The paper's own qualification also holds: "The example is about these particular data, without any assertion about all possible representations of the family."

### 5.3 Context the paper does not state

- **This example does not need the saving.** On this family τ = 12 (exact branch and bound) and 3ν = 27. Even the bill without any saving, 2m_c + c₁ + c₂ = 18 + 5 + 0 = 23, is within 3ν. The second cycle has five faces of slack. So Section 13 shows how two removals are booked and that the two criteria have different hypotheses. It does not show a family where Theorem 2 is needed to reach 3ν. The mixed case behaves the same way (bill 26 ≤ 30).
- **Our searches found no such family either.** In 5,000 planted instances with sides added on the helper cycle (§6.4), 17 covers needed the saving for the additive bill. In the six we solved exactly, the given packing was not maximum (ν > m), and τ was far below 3m.
- **The heading** at L576 says "product criteria", but the paragraph is about [matching].

## 6. Independent checks run on 25 December 2026

All scripts are our own, standard library only, run with `python -I`. They are not part of this repository.

### 6.1 Lean and the repository's own checks

See §2.

### 6.2 Section 13 and mkt2re (`ex13.py`)

See §5. Exact ν and τ, the closure, the marks, the 21-face cover, the six clause-2 failures and the mixed case.

### 6.3 Local lemmas from first principles (`local.py`)

No step of the paper is assumed. Helpers are modelled only by "each side touches exactly one helper row, rows avoid the source rows, options by parity". Points range over the rim, both apices and one or two fresh points, which suffice up to relabelling.

- **(a) Contact structure, rims 4–16.**
  - Every face lies in at most two sides.
  - The touch criterion of L376–379 and L460–462 holds.
  - The contact graph is bipartite on rims ≥ 6.
  - Each side touches exactly the two source rows at its centre.
- **(b) Cost.**
  - Rim 6: c = α on all 4,096 side sets, checked against a direct exact face cover.
  - Rim 8: #sides − matching = α on all 65,536 side sets.
  - Square: the formula of L462–468 equals the exact cover on all 256 side sets. c > 2 always has an adjacent pair with different apices. c ≥ 4 always gives the pattern of §12.
- **(c) Anchor lemma (§4), rims 4, 6, 8.** In all 8 + 14 + 22 cyclic-helper and 2 + 4 + 6 paired-helper configurations:
  - each contact face has exactly one K-point;
  - the common K-point exists and is a centre;
  - A, B ∉ K;
  - the side centred at the anchor makes contact through its rim triple.
- **(d) Bound c ≤ k + 1.** No independent set of k + 2 sides has a common cyclic helper on rims 6, 8, 10 or 12 (12, 96, 660 and 4,224 sets, with cores anywhere, including an apex or a fresh point). With a paired helper, the largest parity-split independent set has 3 sides on rim 6 and 2 on rims 8–12. The search is not vacuous: (k+1)-sets with a cyclic helper exist on rims 8 and 10, and §13 is one of them. The dynamic programme was cross-checked by brute force on 600 helpers.
- **(e) The square pattern** has no cyclic and no paired helper.

### 6.4 Executable transcription of Theorems 1 and 2 (`thm.py`, `t1planted.py`)

**What is transcribed.**

- **Theorem 2 construction:** activation; the three cases of §7; the choice of obliged defaults at L315–319; and the §8 rule. That rule switches either member of the first conflicting pair, then a member of the second pair whose switched free face differs. Wherever the proof says "either", the choice is random. Any impossible step raises an error.
- **Theorem 1:** c_i, the hypothesis check, all the tests, the flexible mark, the cover, the scan, and the augmentation.
- **The checker** tests outputs against the input only: m + 1 rows of F pairwise avoiding, or faces covering F with at most 3m of them.

**Theorem 2, planted instances.** Y = 0123 with one to four active marks, fixed and flexible, on one to four cycles. Helpers are cyclic or paired, often shared. Some instances have coinciding switched faces, plus extra domains and noise. Marks are recomputed from the rows, and every Y ∈ F∖B with no unmarked initial face is tested.

- 300,000 generated, 129,249 valid. 605,765 (R, Y) cases, each run three times with fresh random choices: 1,817,295 constructions.
- By active marks: 41,141 with one, 55,597 with two, 39,286 with three, 97,330 with four.
- Opposite-parity operation: 89,514 cases. A helper with two active requests: 96,566. One conflicting pair: 46,471. Two conflicting pairs: 7,494.
- **0 failures.** Every construction returned a valid packing of size m + 1.
- **The rules have teeth:**
  - Choosing the second switch with the *same* free face as the first was possible in 2,339 cases, and it failed in all 2,339.
  - Ignoring the distance and direction rules failed in 336,072 of 821,252 cases.

**Theorem 1, planted over-budget cycles.** k + 1 independent simple sides on one cyclic helper, taken from the solutions of (d) and realised as actual families on rims 4, 8 and 10. Extra sides, domains and noise were added, and in 30 % of instances a pair through the rim triple of one side (the mixed case).

- 60,000 instances, 47,302 valid.
- 43,565 over-budget cycles: condition (1) at 38,544, condition (2) at 3,749.
- Outcomes:
  - 20,826 packings from a successful test;
  - 7,456 packings from an uncovered row through Theorem 2;
  - 14,961 covers within 3m using flexible marks.
- 0 failures. No cycle had c > k + 1 with every test failing.

On the 129,249 Theorem 2 instances, Theorem 1 gave 87,512 packings and 41,734 covers, with 0 failures.

These runs test the proof's rules and the order of the steps as written. They complement the proofs and do not replace them.

## 7. Conclusion for the reviewer

- **Sections 3–12 are correct.** Every step was re-derived (§3). The text has seven terse places (steps 2, 5, 7, 13, 14, 18 and 22). Four of them want an added sentence: steps 7, 13, 14 and 18. None is a gap in the mathematics.
- **Lean** certifies the restoration on one rim (§7) and the contact and augmentation facts of §§3 and 9, for all lengths. The cross-domain parts (§§4, 6, 8 and 9–12) remain written. Our first-principles searches and 1.8 million transcribed constructions agree with them.
- **The running-time claim holds**, in O(f³).
- **The Section 13 claim is true**, through clause 2, with six witness pairs. On that family the trivial bill already fits, so it contrasts hypotheses, not strength.

---

Prepared on 25 December 2026 with assistance from Anthropic's Claude.
