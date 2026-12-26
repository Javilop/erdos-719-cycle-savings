# Simultaneous savings on cycles of four-sets

Javi Lopez · 18 December 2026

[Article (PDF)](paper.pdf) · [LaTeX source](paper.tex) · [Algorithm](checks/construct.py) · [Checks and scope](checks/README.md) · [Public workflow](https://github.com/Javilop/erdos-719-cycle-savings/actions/workflows/verify.yml)

## Result

A packing of four-element sets contains no two sharing a triple. A cover is a set of triples meeting every four-set by inclusion.

The paper starts with a packing of size *m* obtained by choosing alternating edges on even cycles and one row from each of several pairs. All choices in separate domains must avoid each other. Theorem 1 gives a local test and a polynomial-time construction. It returns either a packing of size *m* + 1 or a cover using at most 3*m* triples. Only cycles exceeding their own allowance for the sides need to meet the extra contact condition in Section 2.

Theorem 2 allows several triples to be dropped from the cover at once. The proof resolves conflicting choices when the same auxiliary cycle or pair is used more than once. The example in Section 13 has two removable positions and fails the separation condition from the [previous matching criterion](https://github.com/Javilop/erdos-719-matching-domains/blob/5fadf2577bcef640d4675dd746f6d9096b46ceb2/paper.pdf) on the displayed data.

For a triple system take the family of **all** its tetrahedra. A cover of size at most three times the maximum packing gives the bound in [Erdős Problem 719](https://www.erdosproblems.com/719) for this input. The contribution is partial. Both theorems use the stated structural hypotheses.

## Restoring a packing on a cycle

For all k ≥ 2, the [formal proof](formal/Rims.lean) constructs the choices in Section 7 on a rim of length 2k. It also checks the side contact criterion and the k+1 augmentation in Sections 3 and 9. The step from local choices to a simultaneous cover across cycles remains a written argument. See the [proof guide and reproduction commands](formal/README.md).

## Checking the global argument

[The steps beyond one rim](GUIDE-e9v95a-global.md) gives a separate treatment of the matchings across domains, the count and the running time. A short standalone check of the configuration in Section 13 is available with `python3 -I -B certify13.py`. Neither this calculation nor the Lean proof for a single rim certifies the global argument. The new note and check were prepared using OpenAI Codex.

## Reproduction

Run the following command at the repository root with Python 3.10 or later. No third-party Python packages are required.

```sh
python3 -B checks/verify.py
```

The [verification guide](VERIFICATION-GUIDE-e9v95a.md) checks the proofs of Sections 3–12, the running time and the Section 13 comparison step by step.

The general proofs are written arguments. The programs test local steps and examples, check outputs directly and reject invalid certificates. The Lean project checks the stated part of the proof. [SHA256SUMS](SHA256SUMS) lists the hashes of the release files other than the manifest itself.

## Attribution and licences

Javi Lopez directed the work and made extensive use of OpenAI Codex (GPT-6) for the mathematics, implementation, checks and writing. The paper cites the antecedents. See [sources](THIRD-PARTY-NOTICES.md), [Python licence](LICENSE) and [article and data licence](LICENSE-DATA).

The [formal directory](formal/) is licensed under [Apache 2.0](formal/LICENSE-APACHE). The article is unchanged.
