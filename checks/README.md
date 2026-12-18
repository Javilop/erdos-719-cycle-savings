# Computing and checking the certificates

Run `python3 -B checks/verify.py` from the repository root. The [driver](verify.py) runs each script, compares its output to [counts.txt](counts.txt) and repeats the controls with two explicit hash seeds. Python 3.10 or later suffices.

## Constructive alternative

From the checks directory the following reproduces the one-saving construction on the example in Section 13.

```python
from construct import solve
from choices import cyclic_rows

cycles = [('89', '01234567'), ('15', '207a46b38c')]
rows = [t for core, rim in cycles for t in cyclic_rows(core, rim)]
rows += list(map(frozenset, ['0178', '0129', '1238', '3458', '4569']))
kind, certificate = solve(rows, cycles, force_savings=True)
print(kind, len(certificate))  # cover 22
```

[construct.py](construct.py) implements Theorem 1. Input points may be strings or integers. A cycle is a core of two distinct points and a cyclically ordered list of distinct points outside the core, of even length at least four. The optional third argument holds the pairs, each given as a common triple and two different outside tips. All domain rows must occur in the input, with no contact between rows of different domains.

The output consists of a tag and a list of faces or packed rows. Every successful return is checked directly against the input. A ValueError indicates invalid or unsupported data. The code need not decide whether the given packing was maximum.

By default, the algorithm can finish as soon as the combined bill fits. With `force_savings=True` it attempts one removal on each over-budget rim even if the combined bill already fits. The more general Theorem 2 also permits several marks on one rim. The two-mark certificate of price 21 in Section 13 is checked separately. Neither construction is an optimization claim.

## Scope of the checks

- [geometry.py](geometry.py) examines the two outside contacts at adjacent sides. It checks the square pattern, and tests necessary conditions for k + 2 independent sides with one helper at rim lengths 6, 8, 10 and 12. The local cycle tests allow partial matchings and need not extend to an actual helper.
- [choices.py](choices.py) tests the choice rule on 1,073 abstract configurations of up to four marks and checks 2,408 path selections up to length 24. In one explicit six-cycle system, two helpers each receive conflicting requests. Three of the four resolutions give a packing of size 25, and the other fails.
- [controls.py](controls.py) runs the construction on all subsets of the sides of a square and a six-point rim, both with and without a specified paired helper. It checks both examples in Section 13, including the first family's full tetrahedron closure and the two packing numbers by independent branching. It also checks an augmentation and rejects eight mutations.

These computations test the stated finite configurations. The proofs for arbitrary lengths, points and numbers of cycles are in the [article](../paper.pdf).
