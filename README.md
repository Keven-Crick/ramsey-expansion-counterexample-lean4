# The Ramsey expansion counterexample and the exact depth for the overlap colouring

[![DOI](https://zenodo.org/badge/DOI/10.5281/zenodo.25390127.svg)](https://doi.org/10.5281/zenodo.25390127) · **Zenodo (PDF + archive):** [10.5281/zenodo.25390127](https://zenodo.org/records/25390127) (Concept DOI: [10.5281/zenodo.25390126](https://doi.org/10.5281/zenodo.25390126)) · **Writeup:** [kevencrick.com/p/ramsey-expansion-counterexample-lean4/](https://kevencrick.com/p/ramsey-expansion-counterexample-lean4/)

This is a Lean 4 formalization of the counterexample of Manuel Bodirsky, Jan Hubička and Matěj Konečný in *A counterexample to the Ramsey expansion conjecture* (arXiv:2612.28215v1). It depends on nothing beyond Lean core (`Init`). It also contains two additional results about their construction.

**Author of the formalization:** Keven Crick (ORCID 0009-0005-1705-5205).
**Mathematics credit:** the class, the full trees T_n, the colouring, Observation 2, Lemma 3, Proposition 4, Proposition 5 and Theorem 1 are due to Bodirsky, Hubička and Konečný. This development formalizes their finite argument.

## What is proved

The language has a unary predicate (red or blue leaves) and a quaternary relation R comparing the split levels of unordered pairs of distinct leaves of the same colour. K is the class of finite structures satisfying two conditions:
- (i) R is a total preorder on such pairs and is false elsewhere;
- (ii) on three red leaves the minimum split occurs exactly twice, and on three blue leaves the maximum occurs exactly twice.

T_n has a red and a blue leaf for every binary word of length n. Red pairs split at their first difference and blue pairs at their last. The colouring is χ_m(x, y) = Σ_i x_i·y_i mod m. All names below are in the namespace `TwoTrees`.

**Results of Bodirsky–Hubička–Konečný, in `RamseyExpansionDisproof/Solution.lean`:**
- `observation2`: a finite structure is in K if and only if every list of at most six of its vertices satisfies the defining laws (this holds essentially by construction; see Scope, item 1).
- `treeK`: every T_n is in K.
- `lemma3`: compatible partial assignments extend to embeddings into T_n realizing prescribed split labels.
- `proposition4`: K has strong amalgamation, with agreement on the common part and images meeting exactly in its image.
- `proposition5`: for m ≥ 2, n ≥ 2m − 3 and every embedding f : T_n → T_N, some red leaf of the copy sees all m values of χ_m against the blue leaves of the copy.
- `infiniteDegree`: for every m ≥ 2 and every C in K, some m-colouring of the embeddings of T_0 into C is surjective on every embedded copy of T_{2m−3}. This is the concrete form used in §4 of the paper.
- `mainTheorem`: the conjunction of `observation2`, strong amalgamation, T_n ∈ K for all n, the two-element T_0, and `infiniteDegree`.
- `noPrecompactRamsey`: no expansion of K satisfies even the pair-level consequences of precompactness and the Ramsey property (see Scope, item 4).

**Finite boundedness, in `RamseyExpansionDisproof/Catalogue.lean`:**
- `finiteBasis`: there is a finite list of structures on at most six vertices with three properties:
  - a structure is in K if and only if none of them embeds into it, which is the paper's definition of finitely bounded;
  - each listed structure is minimal;
  - every embedding between listed structures is onto.
- `testSpec` certifies the Boolean minimality test used to build the list.

**Additional results** (not stated in arXiv:2612.28215; no claim of priority):
- **`sharpDepth`.** For every m ≥ 2 and every n:

  > (every embedding of T_n into every T_N has a red leaf seeing all m colours under χ_m) ⟺ n ≥ 2m − 3.

  So the depth 2m − 3 in Proposition 5 is exact for this colouring. The converse direction embeds T_{2k} into T_{3k}, with k = m − 2, by mapping consecutive two-bit blocks as follows: red (a, b) ↦ (1, a, b), and blue (c, d) ↦ (1 − cd, c, d).
- **`sixMinimal`.** An explicit six-vertex structure fails the laws, while every proper substructure satisfies them. So the bound six in Observation 2 cannot be lowered to five.

## Scope and disclosures

1. **Observation 2 holds essentially by construction.** In this formalization K is defined by a single law on six variables, so `observation2` follows almost directly from the definition. Its length bound carries little content: the variant with "at least six" is also true. The content of the paper's Observation 2 lies elsewhere:
   - the six-variable law encodes conditions (i) and (ii), which is checked against the paper by reading the definitions;
   - `sixMinimal` shows that six is needed;
   - `finiteBasis` gives the explicit finite forbidden family.
2. **Finite boundedness: two forms.** `mainTheorem` contains the six-vertex local characterization (`observation2`). The forbidden-family form, which is the paper's definition, is the separate theorem `finiteBasis` in `Catalogue.lean`. The list retains labelled isomorphic copies and is not evaluated; its exactness is proved without enumeration.
3. **Ramsey degree.** Arrows and Ramsey degrees are not defined as Lean objects. `infiniteDegree` is the paper's concrete statement. The step to "T_0 has infinite Ramsey degree" (take m = t + 1 to exclude every finite degree t) is immediate but not formalized as a separate theorem.
4. **Precompact Ramsey expansions.** `noPrecompactRamsey` is stated for an interface `PairExpansion`. It records:
   - expansions on fixed vertex sets;
   - functorial restriction along embeddings;
   - reducts forming exactly K;
   - finitely many expansions of T_0;
   - Ramsey arrows for expansions of T_0.

   A precompact Ramsey expansion yields such an interface. The theorem therefore assumes less than the paper's notion, so the conclusion is at least as strong.
5. **`sharpDepth` concerns χ_m only.** It concerns the single colouring χ_m and the conclusion that **one** red leaf sees all colours. Different red leaves of the converse embeddings may miss different colours. It gives no lower bound for other colourings and no statement about the depth needed for Ramsey degree at least m.
6. **Not formalized:**
   - the Fraïssé limit and its homogeneity;
   - the homogeneous-structure form of the Ramsey expansion conjecture;
   - the topological-dynamics consequences;
   - distality, VC-minimality, amenability and the other remarks in §5 of the paper.
7. **Representation choices.**
   - Words are functions on zero-based coordinates.
   - Split levels are represented by natural-number labels realizing the preorder exactly.
   - Strong amalgamation is stated for embeddings out of a common member of K.
   - "Two-element" is stated as `(T 0).all.length = 2`. The vertex type is `Bool × Word 0`.

## Build and check

Requirements: Lean 4.37.0. There are no external packages.

```bash
sha256sum -c SHA256SUMS
lake build
lake env lean checks/Audit.lean
lake env lean checks/BasisAudit.lean
lake env leanchecker --fresh RamseyExpansionDisproof.Catalogue
```

The two modules in `RamseyExpansionDisproof/` contain 1,125 lines, 66 theorems (17 public) and 40 definitions.
- `Solution.lean` imports only `Init`. `Catalogue.lean` imports `Solution`.
- They contain no `sorry`, no `axiom` and no `native_decide`.
- `checks/Audit.lean` prints the axioms of the 15 public theorems of `Solution.lean`. `checks/BasisAudit.lean` does the same for the 2 public theorems of `Catalogue.lean`, and reduces four small instances of the minimality test in the kernel.

**Independent checks.** These used the unmodified sources with the official Lean 4.37.0 release binaries (commit 8ace68f13a4e75a6379035dc8cb6366221ca8c1d) on x86-64 and on aarch64.
- **Kernel checks.** On both architectures, `lake build` completes with 0 errors and 0 warnings, and `lake env leanchecker --fresh` replays the environment in the kernel. `#print axioms` for the 17 public theorems reports only `propext`, `Classical.choice` and `Quot.sound` (`memWords` uses only `propext` and `Quot.sound`). The tables are identical on the two architectures.
- **Altered statements rejected.** An automated mutation run produced 185 altered versions of the statements and definitions, and Lean rejected 167 of them.
  - **Falsifying variants:** 89 were classified as falsifying, and 88 of these were rejected. The single accepted one replaces "at most six" by "at least six" in `observation2`. That variant is itself a true statement (see Scope, item 1).
  - **Hypothesis-dropping variants:** all 24 were rejected.
  - **The other 17 accepted variants are expected.** Ten strengthen a hypothesis or weaken a conclusion, so they remain true. Seven are planted controls that only duplicate a hypothesis.
- **Targeted variants rejected.** Ten targeted variants were all rejected:
  - depth 2m − 4 in `sharpDepth`, in `proposition5` and in the degree statement;
  - an extra colour in the row condition;
  - five vertices in `observation2`;
  - a three-element T_0;
  - a linear comparison in the six-vertex witness;
  - embeddings without reflection;
  - the expansion interface without precompactness;
  - the tree laws without "exactly twice".

## Licence

Apache-2.0 (see `LICENSE`).

## How to cite

Keven Crick, *The Ramsey expansion counterexample and the exact depth for the overlap colouring* (Lean 4 formalization), 2026. Please also cite M. Bodirsky, J. Hubička and M. Konečný, *A counterexample to the Ramsey expansion conjecture*, arXiv:2612.28215.

---

## Manuscript & Fail-Closed Verification

- **Manuscript:** `latex/main.pdf` (sources in `latex/main.tex`, `latex/references.bib`, `latex/main.bbl`, Version `v1.0.0`, Apache-2.0)
- **Fail-Closed Verification:** `python3 -IB repro/verify_all.py` (add `--lake /path/to/lake` for live build, audits, and `leanchecker --fresh`)
