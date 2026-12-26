# Erdős #719, e9v95a — the steps beyond one rim

This note addresses the open checks in the 26 December review. It gives a written proof using two small matchings to coordinate the choices, a way to bound construction time, and hand certificates for §13. It also corrects the notation of one example in the earlier guide. The result remains a **conditional partial result**. Neither this note nor the single-rim Lean development certifies a general solution of #719.

References P are to [paper.tex at db50ee9](https://github.com/Javilop/erdos-719-cycle-savings/blob/db50ee9bd3b5326e60daaa7005f7e450982e4e60/paper.tex). The [Lean file](https://github.com/Javilop/erdos-719-cycle-savings/blob/db50ee9bd3b5326e60daaa7005f7e450982e4e60/formal/Rims.lean#L263-L455) supplies the local matching operations at lines 263, 294, 351, 366, 424 and 443. Everything below involving more than one domain is a written argument. M denotes [the matching-domain paper cited at P619–620, commit 5fadf25](https://github.com/Javilop/erdos-719-matching-domains/blob/5fadf2577bcef640d4675dd746f6d9096b46ceb2/paper.tex#L99-L134).

## 1. Reducing external choices to one bit per simple side

[P64–153](https://github.com/Javilop/erdos-719-cycle-savings/blob/db50ee9bd3b5326e60daaa7005f7e450982e4e60/paper.tex#L64-L153). Rows are four-sets, faces are triples, and any shared face counts as contact. A cycle with core $AB$ supplies rows $ABuv$ for the edges $uv$ of a $2k$-rim. A pair supplies $H+x,H+y$ with $|H|=3$. The options are respectively the two alternating matchings and the two singleton rows. Only rows of **different domains** must avoid one another. Point sets may overlap.

A blocker hits both options. A cycle blocker without a face $ABu$ must have exactly one core point. Zero would allow only two points of contact, and with both core points any contact gives such a face. Its other three points must contain an edge of each parity, forcing two incident edges. This is precisely a side. For a pair, a blocker contains $H$ or has two points of $H$ and both tips. Buy $H,h_1xy,h_2xy$ with distinct $h_1,h_2\in H$ since every two-subset of $H$ hits $\{h_1,h_2\}$.

For a simple side record either a blank or $(j,\epsilon)$ for the unique outside row it touches, with domain $j$ and option bit $\epsilon$. Every domain row belongs to exactly one option. Two avoiding simple sides at opposite-parity centres of the same rim give $k+1$ rows there by deleting the centres, matching the even paths and adjoining both sides. A side touches only the two source edges incident to its centre. Every retained domain row already avoids all outside domain rows. Thus the **only** obstruction to completing this augmentation is a pair of labels $(j,0),(j,1)$. Two blank labels cause no obstruction.

### Why a failed adjacent test gives an anchor

[P172–209](https://github.com/Javilop/erdos-719-cycle-savings/blob/db50ee9bd3b5326e60daaa7005f7e450982e4e60/paper.tex#L172-L209). Write adjacent sides $Axyz,Byzw$ with consecutive $x,y,z,w$. The four points are distinct even on a square. Two faces of each side already occur in source rows, leaving possible helper contacts $xyz$ or $Axz$ and $yzw$ or $Byw$. A helper row cannot equal a side since the latter touches source rows. Each contact is therefore exactly a triple.

In a cyclic helper with core $K$, each contact has one core point. Zero is impossible and two give an initial face shared by both incident helper rows, violating simplicity. In a paired helper each contact has exactly two points of $H$, as three would touch both ends. Of the three pairs in $H$, choose $K$ different from both pairs just seen. It meets each in one point. Either way the contacting row is the contact triple plus the unused point of $K$, which is outside the side.

Neither source apex is in $K$. For instance, $A\in K$ would give second row $Ayzw$ or $AByw$, touching a source row through $Ayz$ or $ABy$. The argument for $B$ is symmetric. If the two $K$-points used were distinct, they would have to be absent from the opposite sides, hence be $x,w$ respectively. But $Axzw$ and $Bywx$ touch source rows through $Azw$ and $Bxy$, and the remaining two possibilities both give $xyzw$, a single row in opposite options. Thus a common $h\in\{y,z\}$ lies in both contacts and every helper row.

Orient from the other centre $u$ towards $h$, relabelling the segment $x,u,h,z$ and apices if needed. The default $Axuh$ contacts through $xuh$ or $Axh$. The switch $Buhz$ contacts through $uhz$, since $Buz$ lacks $h$. Fix the orientation once per mark.

**Correction to [the previous guide, line 74](https://github.com/Javilop/erdos-719-cycle-savings/blob/db50ee9bd3b5326e60daaa7005f7e450982e4e60/VERIFICATION-GUIDE-e9v95a.md#L74).** In the original $x,y,z,w$ notation, if both contacts use the same pair of $H$, their shared pair must be $yz$ and the contacts must be $xyz,yzw$. Write $H=yzt$ with $t$ outside **both** sides, since a side containing $H$ would touch both ends. Here $t$ cannot be the rim point $w$. Either $K=yt$ or $K=zt$ works. This correction concerns the illustrative notation in that guide. P185–190 already permits the choice for each request separately.

## 2. Simultaneous removal, including repeated helpers

[P211–286](https://github.com/Javilop/erdos-719-cycle-savings/blob/db50ee9bd3b5326e60daaa7005f7e450982e4e60/paper.tex#L211-L286). Let $\mathcal B$ contain all sides and all paired blockers. A fixed mark gives a side with blank label, and a flexible mark gives the oriented pair above. Assume marked points on each rim are at cyclic distance at least three, and flexible marks of the same parity on a rim point the same way. Suppose $Y\in\mathcal F\setminus\mathcal B$ contains no unmarked initial face. Activate the marks whose $b=ABu$ lie in $Y$.

Three invariants control all cross-domain interactions.

1. **At most four active marks, at most two on a rim.** The $b$ are distinct triples of $Y$, since a repeated triple across rims would be in two domain rows from different domains. A fixed core leaves at most two further points in $Y$. Every unaffected domain has a $Y$-avoiding option by the blocker argument. With no active marks simply combine these options and add $Y$.
2. **Disjoint neighbour pairs.** Every point at distance one or two from an active centre is outside $Y$ by spacing and the absence of unmarked initial faces. On one rim spacing separates the neighbour pairs. Across rims a common neighbour $v$ gives source rows $b+v,b'+v$ sharing the triple $(b\cap b')+v$, impossible.
3. **A helper avoids $Y$ in both options and serves at most two active requests.** Its rows all contain $h\notin Y$. A row touching $Y$ would then contain at least two of $b$, so would touch the source row $b+h$. In particular the helper is unaffected. Its anchors are distinct by item 2. A cyclic core has only two places. Three anchors in a paired core would give $H\cap Y=\varnothing$. Each default consists of two points of $Y$ and its two neighbours. Its contact needs two points of $H$, so each of three disjoint neighbour pairs would lie inside $H$.

Each chosen side meets $Y$ in exactly two points, $Au$ or $Bu$ in the oriented notation. An affected domain row hits $Y$ exactly when its edge contains an active point, because its core is in $Y$.

### Local counts and obligations

[P288–325](https://github.com/Javilop/erdos-719-cycle-savings/blob/db50ee9bd3b5326e60daaa7005f7e450982e4e60/paper.tex#L288-L325). The table records the data passed from the one-rim step to the global choice. A fixed mark can use either direction and only its default.

| Active centres | Omit | Matched edges | Side choices |
|---|---|---:|---|
| One | Centre and next point | $k-1$ | One |
| Two of equal parity | Each centre and next point in the same direction | $k-2$ | Two |
| Two of opposite parity | Both centres | $k-1$ | One default, locked, the other mark unused |

In the middle row the two arc lengths are even and each loses two vertices, leaving even paths. The original centres are at distance at least four, so moving either forward by one keeps distance at least three. In the last row the two odd arc lengths each leave an even number of interior points. Each chosen centre is omitted, so no selected side touches a retained edge. Every affected cycle contributes exactly $k$ rows.

If two cycles use the last row they exhaust the four active marks. Choose one locked default on each so they do not have a common helper. For either chosen first default, at most one candidate in the second cycle can share its nonblank helper by item 3.

### Two matchings on the selected requests

[P326–366](https://github.com/Javilop/erdos-719-cycle-savings/blob/db50ee9bd3b5326e60daaa7005f7e450982e4e60/paper.tex#L326-L366). Start with defaults. Join two selected flexible requests in $E$ when they forbid both options of a single helper. This is a matching by item 3. Each edge needs exactly one switch. No edge has two locked endpoints by the preceding choice. We keep all requests off $E$ at default.

Check which faces can cause collisions across affected cycles. Each side has two source faces. A flexible side has one more face in its helper. All remaining faces are free. Indeed the remaining rim triple and apex-plus-neighbours possibilities are in no source row, since the neighbours are nonadjacent even on a square. Simplicity and the unique contact exclude any further outside domain face. A domain face shared across the two sides would therefore require the same domain. Their source domains differ and helpers are unaffected, leaving only a common helper. There at least one choice is a default. Its entire side omits the other anchor by item 2, whereas the other helper contact contains that anchor.

A free face of a default contains both neighbours and exactly one point of $Y$, so such faces never coincide between different marks. The sole free face of a switch is $Buz$, with two points $Bu$ of $Y$. It cannot equal a default free face. At most two marks can propose any given switch face, because their distinct active triples $b\subset Y$ must contain this same pair $Bu$. Thus equality of proposed switch faces defines a second matching $E'$.

For a single edge of $E$ switch any unlocked end. For two edges all four marks are selected, so none can be locked, since a lock entails an unused mark. Switch any end of the first edge, then choose the end of the second that is not its $E'$-neighbour. This proves that the helper constraints and side avoidance can hold together. Every helper has an allowed option, every other unaffected domain can avoid $Y$, and no chosen side touches any further outside row. Combining the restored cycles with these options and $Y$ gives $m+1$.

Consequently at $m=\nu$ the unmarked initial faces cover everything outside $\mathcal B$, giving $\tau(\mathcal F)\le 2m_c-|R|+\tau(\mathcal B)$. This uses no algorithm for minimizing $\tau(\mathcal B)$.

## 3. Why one saving per costly cycle suffices

[P369–409](https://github.com/Javilop/erdos-719-cycle-savings/blob/db50ee9bd3b5326e60daaa7005f7e450982e4e60/paper.tex#L369-L409). If $c=k+1$ and the specified adjacent simple pair exists, its test already gives an augmentation or the required mark. Otherwise, when $c>k$, all sides must be simple under Theorem 1.

On $2k\ge6$ rim points the contact graph of the sides joins equal centres and also adjacent centres with equal apex. Colour by centre parity XOR apex bit. There is no triangle, so a face covers at most two sides. Assign each side to one face covering it. The co-assigned pairs form a matching. Conversely every matching can be covered using one common face per matched edge and one face per remaining side. Thus the price $c$ is the number of vertices minus the matching number, which equals the independence number by Kőnig's theorem.

An independent set $I$ of size $c>k$ has at most one side at each centre, uses both parities, and has two adjacent centres with different apices. Test every opposite-parity pair in $I$, stopping on success. If none succeeds, the labels from §1 have one common helper and a bit determined by parity. Indeed, one side of either parity forces all labels on the opposite parity. The adjacent pair now supplies a mark. To get the price bound, suppose $c\ge k+2$.

- **Paired helper** ([P412–426](https://github.com/Javilop/erdos-719-cycle-savings/blob/db50ee9bd3b5326e60daaa7005f7e450982e4e60/paper.tex#L412-L426)). At least three centres have the same parity. Their sides touch the same four-set $P$, so their pairwise intersections each contain at least two points of $P$. On a rim of length at least eight, three same-parity points include two at distance at least four, since the cycle on that parity has length at least four and no triangle. Such sides could share only their apex. On six points the three same-parity rim triples meet pairwise in just one opposite centre. This forces a common apex $A$, and each resulting shared pair must be inside $P$. Hence $P$ consists of $A$ and the three opposite centres. An occupied opposite centre uses the other apex by adjacency, meeting $P$ in just its centre. Changing one point of $P$ cannot raise this to a triple.
- **Cyclic helper** ([P428–457](https://github.com/Javilop/erdos-719-cycle-savings/blob/db50ee9bd3b5326e60daaa7005f7e450982e4e60/paper.tex#L428-L457)). By §1 its core $K$ avoids both apices. Each occupied rim triple contains precisely one point of $K$. Indeed the contact includes one, and the unused point is outside the entire side. Each point serves at most three centres, so $5\le c\le6$, both core points are on the rim, and $k=3$ or $4$. Every occupied adjacent pair has a member in $K$ by the anchor argument. For core distance one or two the symmetric difference of their closed rim neighbourhoods has size two or four. At distance three, each length-three arc between the core points has two adjacent internal centres outside $K$, of which at least one must be omitted. This leaves at most four candidates on six points and five on eight. At distance four on eight points write $K=04$. Six occupied centres require $7,0,1,3,4,5$. The contacts at $1,3$ give helper edges through $2$, with possible second endpoint $1$ or the first apex, and $3$ or the second apex respectively. Both edges lie in the same matching, hence coincide and use a common apex $A$. Adjacency at $0,4$ forces apex $A$ also at $7,5$. The same argument gives helper edge $A6$ in the matching containing $A2$, a contradiction.

**The square** ([P459–502](https://github.com/Javilop/erdos-719-cycle-savings/blob/db50ee9bd3b5326e60daaa7005f7e450982e4e60/paper.tex#L459-L502)). Each apex class is a clique. Between classes only equal centres touch. A rim triple occurs at one centre with at most two apices, and an apex with two rim points occurs in at most two rim triples. Thus a face again pays for at most two sides. Pair within classes, first pairing across classes at a common centre when both counts are odd and this is possible. The half-total rounded up is attained except when both counts are odd and there is no cross edge. In that case rounding up within each class is necessary.

For $c>2$ some adjacent centres use different apices, since otherwise one class is empty or both classes occupy only the same parity. Test all such pairs until one succeeds. If all fail we obtain a mark. A cost of four or more needs at least seven sides by the formula ($3+3$ forces a common centre and $4+2$ costs three). Therefore after relabelling one can choose apex $A$ at both even centres and $B$ at both odd centres. All four even–odd tests have failed. Their labels force the same helper with opposite bits by parity, irrespective of same-parity contacts. A cyclic helper core must hit every rim edge by the anchor argument, forcing two opposite points. Both then lie in the rim triple of a remaining centre, impossible. With a paired helper the row meeting both even sides takes either their respective rim triples or the face $A$ plus both odd points. Two rim triples force the entire rim, touching the odd sides too and violating simplicity. One of each gives a source side, violating cross-domain avoidance. The row thus contains $A$ with both odd points. Its partner must contain $B$ with both even points. Their union has size five and cannot contain these disjoint triples.

**Total** ([P504–514](https://github.com/Javilop/erdos-719-cycle-savings/blob/db50ee9bd3b5326e60daaa7005f7e450982e4e60/paper.tex#L504-L514)). In the absence of an earlier augmentation take one mark at each $c_i>k_i$. The spacing and orientation conditions then hold automatically. The price, allowing overlaps to reduce it, is at most
$$
3p+\sum_i \big(2k_i+c_i-\mathbf 1_{\{c_i>k_i\}}\big)\le 3p+3m_c=3m.
$$
Any row missed by this list is outside $\mathcal B$ and gives the augmentation in §2. At maximum $m$ this proves the conditional bound. For a triple system with $e$ triples use the family of **all** its tetrahedra. Deleting a cover gives $e-\tau\le \operatorname{ex}_3(n,K_4^{(3)})$, while grouping each packed tetrahedron's four disjointly used triples into one part gives $e-3\nu\le e-\tau$ parts ([P73–79](https://github.com/Javilop/erdos-719-cycle-savings/blob/db50ee9bd3b5326e60daaa7005f7e450982e4e60/paper.tex#L73-L79)).

## 4. Construction time and its assumptions

[P563–574](https://github.com/Javilop/erdos-719-cycle-savings/blob/db50ee9bd3b5326e60daaa7005f7e450982e4e60/paper.tex#L563-L574) claims polynomial time. For the [earlier guide's more specific bound](https://github.com/Javilop/erdos-719-cycle-savings/blob/db50ee9bd3b5326e60daaa7005f7e450982e4e60/VERIFICATION-GUIDE-e9v95a.md#L99-L116) let $f=|\mathcal F|$. Use constant-size keys of unit-cost point identifiers, with exact comparisons and expected constant-time dictionary operations. There are $2m$ distinct domain rows and at most $4m_c$ candidate sides counted with source multiplicity.

1. Index the input, validate membership and avoidance of domain rows, and compare each candidate side present with all domain rows. This costs $O(f+m^2)$ including all outside-contact counts, labels and contact triples.
2. On each long rim build the contact graph in $O(k_i^2)$ comparisons. Its maximum degree is three. At most $O(k_i)$ augmenting-path searches of linear cost and a final alternating search give a maximum matching and an independent set. For the latter, start from unmatched left vertices, follow unmatched edges left-to-right and matched edges right-to-left. Reached left vertices and unreached right vertices form an independent set, with one endpoint per matched edge plus all unmatched vertices. Squares have constant size. Thus the sum is $O(m^2)$.
3. There are $O(\sum_i k_i^2)=O(m^2)$ tests. Even if each scans all domain rows against the **two sides** and constructs the local paths, it costs $O(m)$ per test. Retained domain rows need no further checks. This gives the stated $O(f+m^3)$ bound. **An optional improvement** is to compare the two precomputed labels in constant time and defer the actual paths and packing to the first success. A failed adjacent test gives its mark from the stored contacts. This reduces the whole testing stage to $O(m^2)$.
4. Index the chosen faces. Check exactly four triples of each row for membership and stop at the first missed row. There is at most one global augmentation to construct. With Theorem 1's one mark per costly rim there are at most $2^4$ assignments, each requiring only a constant number of extra sides to test against the domain rows. A final packing check costs $O(m^2)$. Checking a cover uses the same four-lookups-per-row scan.

Thus the deferred implementation takes **expected $O(f+m^2)$** in this model. For deterministic comparison dictionaries, store just the $O(m)$ candidate and domain rows, mark their presence during one scan of $\mathcal F$, then index the chosen faces for a second scan. This gives $O(f\log(m+2)+m^2)$ with unit-cost ordered identifiers. Either approach avoids deciding $m=\nu$.

These are construction bounds. The repository's [checks/construct.py, lines 86–109](https://github.com/Javilop/erdos-719-cycle-savings/blob/db50ee9bd3b5326e60daaa7005f7e450982e4e60/checks/construct.py#L86-L109) and [155–184](https://github.com/Javilop/erdos-719-cycle-savings/blob/db50ee9bd3b5326e60daaa7005f7e450982e4e60/checks/construct.py#L155-L184) also rescan retained rows in trial packings, sort the family and use nested cover scans. The stated times do not describe that literal Python execution. Neither bound includes optimizing the unrestricted cover of $\mathcal B$ in Theorem 2.

## 5. Section 13 by hand

[P517–560](https://github.com/Javilop/erdos-719-cycle-savings/blob/db50ee9bd3b5326e60daaa7005f7e450982e4e60/paper.tex#L517-L560). Write $C_i$ for core $89$ plus edge $i$ of `01234567` and $D_j$ for core $15$ plus edge $j$ of `207a46b38c`, numbering edges from zero with the last edge wrapping around. A $D$-row omits $9$. The only ones containing $8$ are $1538,158c$, neither containing consecutive first-rim points. Hence the domains avoid each other. A side on either rim cannot be a row of the other domain, as it would touch source rows. Of the five extras below, none is a second-rim side. Point $9$ is absent from that domain, and the remaining possible triples $078,238,348$ are not consecutive there.

| Centre | Side | Touched $C$ indices | Touched $D$ index | Face there | Forbidden $D$ option |
|---:|---|---|---:|---|---|
| 0 | 0178 | 7, 0 | 1 | 017 | odd |
| 1 | 0129 | 0, 1 | 0 | 012 | even |
| 2 | 1238 | 1, 2 | 7 | 138 | odd |
| 4 | 3458 | 3, 4 | 7 | 358 | odd |
| 5 | 4569 | 4, 5 | 4 | 456 | even |

The five sides avoid one another by the ladder rule and none contains either core. Marks $0\to1$ and $4\to5$ have distance four and agree in direction. Deleting $890,894$ from the eighteen initial faces and adding $017,012,123,345,456$ gives the claimed 21-cover. Each $C$-edge keeps at least one endpoint payment.

### Direct comparison with mkt2re

Under [M99–117](https://github.com/Javilop/erdos-719-matching-domains/blob/5fadf2577bcef640d4675dd746f6d9096b46ceb2/paper.tex#L99-L117) each cycle is a matching domain with the two perfect alternating options. Whichever matching is chosen, **all** endpoints are paid for, leaving precisely the five sides. Each hits both options on $C$ and only one on $D$. Thus [M119–134](https://github.com/Javilop/erdos-719-matching-domains/blob/5fadf2577bcef640d4675dd746f6d9096b46ceb2/paper.tex#L119-L134) makes all five singles of the isolated component $\{C\}$. There is no double and the other component is $\{D\}$. Clause 1 is vacuous. Clause 2 fails exactly for the Cartesian product of the opposite forbidden-bit classes, giving six unordered pairs by centre
$$
(0,1),\ (0,5),\ (1,2),\ (1,4),\ (2,5),\ (4,5).
$$
All four remaining pairs allow the opposite option on $D$. This is precisely the scope of [P576–586](https://github.com/Javilop/erdos-719-cycle-savings/blob/db50ee9bd3b5326e60daaa7005f7e450982e4e60/paper.tex#L576-L586), concerning these data. Even the unsaved bill is $18+5=23\le27$.

### Why the packing number is nine

Take any packing with $a$ even-centred and $b$ odd-centred sides. Its $C$-edges avoid the selected centres, leaving a matching of size at most $4-\max(a,b)$ by the two rim colour classes. There are at most five $D$-edges. The total is at most $9+\min(a,b)$.

If both parities occur, a $D$-edge of each parity is forbidden, ruling out both perfect matchings and saving at least one from this bound. This settles $\min(a,b)\le1$. The remaining case requires both odd centres $1,5$ and at least two even centres.

- If centre $0$ occurs, at least one of $2,4$ also occurs. The forbidden $D$-edges include indices $0,1,4,7$. Deleting those edges leaves paths of orders $1,3,3,3$, hence at most three matched edges. This saves the required two.
- Otherwise the centres are exactly $1,2,4,5$. Remaining $C$-vertices $0,3,6,7$ allow just one edge in a matching. Thus at most $4+1+4=9$ rows can be taken.

Alternating options attain nine. The mixed pair $123s,123t$ adds at most one row, and one can be added to the alternating packing. Both new rows touch only the side centred at 2 among the old rows. Hence that side has three outside contacts while both marked pairs remain simple.

### A 12-cover and the matching lower bound for its size

No face lies in three rows. Across the two cycles there is no contact. On either cycle a common face of two rows contains the core, so cannot lie in a side, and it lies on just two incident edges. No two sides touch. Thus $\tau\ge\lceil23/2\rceil=12$. The following triples suffice.

| Triples in order | Rows they pay for, in order |
|---|---|
| 018, 129, 238, 348, 456 | The five sides respectively paired with $C_0,C_1,C_2,C_3,D_4$ |
| 589, 789 | $C_4,C_5$ together and $C_6,C_7$ together |
| 15b, 158, 125, 157, 15a | $D_5,D_6$ then $D_7,D_8$ then $D_9,D_0$ then $D_1,D_2$ then $D_3$ |

### Why the triple shadow has no extra tetrahedra

In the shadow, the link of a point $v$ has edge $xy$ exactly when $vxy$ occurs. A tetrahedron through $v$ needs a triangle in its link.

- Through both $8,9$, the other points must be first-rim vertices since the triples containing $89$ have this form. In the link of $9$ with $8$ removed the only edges are the first rim and chords $02,46$. Neither chord occurs with $8$. Hence only $C$-rows arise.
- Through $9$ alone of the two, the same link has only triangles $012,456$, yielding the two sides with apex $9$.
- Through $8$ alone, the link after removing $9$ consists of the rim and edges $17,13,35,15,1c,5c$. Its triangles $017,123,345,135,15c$ give the three remaining sides and $D_7,D_8$.
- With neither point, every available triple contains $1$ or $5$. A tetrahedron must therefore contain both. Write it $15uv$. If $uv$ were not a second-rim edge, $1uv$ and $5uv$ could only come from the five extra sides. They give disjoint lists of possible $uv$, respectively $07,02,23$ and $34,46$. This leaves only $D$-rows.

This proves closure without a clique search. As a separate small check, [certify13.py](certify13.py) uses only the Python standard library. Run `python3 -I -B certify13.py`. It checks the certificates, splits the packing problem into 32 side subsets and two independent rim matchings per subset, and compares shadow tetrahedra directly. The observed face counts were 26 faces of multiplicity one and 33 of multiplicity two. All 32 fixed side subsets allowed a maximum total of nine. This computation concerns §13 alone.
