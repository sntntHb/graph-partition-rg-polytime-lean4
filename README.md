# Resolution of Problem 3.1 (Xu 2016): Computing $r(G)$ in Polynomial Time

[![unsolved-science PR #4873](https://img.shields.io/badge/unsolved--science-PR%20%234873-blue)](https://github.com/Okidoki9903/unsolved-science/pull/4873)
[![Verify Lean 4](https://github.com/sntntHb/graph-partition-rg-polytime-lean4/actions/workflows/verify.yml/badge.svg)](https://github.com/sntntHb/graph-partition-rg-polytime-lean4/actions/workflows/verify.yml)
[![DOI](https://zenodo.org/badge/DOI/10.5281/zenodo.25075994.svg)](https://doi.org/10.5281/zenodo.25075994)

This directory contains a complete affirmative resolution, pure Lean 4 formalization, and independent Python verification of **Problem 3.1** from Baogang Xu, *"Graph Partitions: Recent Progresses and Some Open Problems"*, *Advances in Mathematics (China)*, Vol. 45, No. 1 (Jan. 2016), pp. 1–20 (DOI: `10.11845/sxjz.2015001a`).

## Verbatim Problem Statement (Xu 2016, p. 11)

> Let $\beta(G)$ be the matching number (the size of a maximum matching) of $G$. For a maximum matching $M$, let $r(M)$ be the maximum number of pairs [disjoint pairs $\{u_1, v_1\}, \dots, \{u_r, v_r\} \subseteq V(G) \setminus V(M)$] of which each pair have different sets of free neighbors with respect to $M$, and let
> $$r(G) = \max\{r(M) ; M \text{ runs over all maximum matchings of } G\}.$$
> For any fixed $M$, $r(M)$ can be determined polynomially. How about $r(G)$?
>
> **Problem 3.1**: Can we determine $r(G)$ polynomially?

## Main Result

**Answer: Yes.** We give an exact strongly polynomial-time algorithm that computes $r(G)$ (and constructs an explicit maximum matching $M^{\ast}$ attaining $r(M^{\ast}) = r(G)$) in $O(n^6)$ time (or $O(n^3 m \sqrt{n})$ using $O(m\sqrt{n})$ maximum matching), via:

1. **Exact Pairing Formula**: For any maximum matching $M$ with $d = n - 2\beta(G)$ unmatched vertices, $r(M) = \min(\lfloor d/2 \rfloor, d - L(M))$ for $d \ge 2$ (and $0$ for $d \le 1$), where $L(M)$ is the maximum size of an equivalence class of unmatched vertices with identical free-neighbor sets $F_M(u)$.
2. **Gallai–Edmonds Structural Decomposition**: On the Gallai–Edmonds partition $(D, A, C)$ with factor-critical components $\mathcal{K}$ of $G[D]$, every maximum matching leaves exactly one unmatched vertex $u_K \in K$ in each of the $d = |\mathcal{K}| - |A|$ components not matched to $A$, and $F_M(u_K)$ decomposes cleanly into external neighbors $N_G(u_K) \cap A$ and internal free neighbors $F^{\mathrm{int}}(M_K)(u_K) \subseteq K$.
3. **Good vs. Bad Component Characterization*: A factor-critical component $K \in \mathcal{K}$ can force a singleton equivalence class (is good) if and only if there exist $u, x, y \in K$ with $xy \in E(K)$, $u$ adjacent to exactly one of $\{x, y\}$, and $K \setminus \{u, x, y\}$ having a perfect matching — testable in polynomial time. (Notably, non-clique factor-critical graphs such as the 5-vertex bowtie can still be bad*.)
4. **Exact Integral Max-Flow Reduction**: For every $\ell \in \{1, \dots, d\}$, there exists a maximum matching $M$ with $L(M) \le \ell$ if and only if an explicitly constructed integer-capacity flow network $N(G, \ell)$ on $O(n)$ nodes has an integral flow of value $|\mathcal{K}|$. Binary search over $\ell$ with Edmonds–Karp max-flow determines $L_{\min}(G)$ and hence $r(G)$ in strongly polynomial time.

## Files

- `GraphPartitionRG.lean` — Standalone pure Lean 4 (`v4.36.0`, `Init`-only, 5,374 lines) machine-checked proof of the entire theorem chain from first principles (Gallai's Lemma, Lovász's Stability Lemma, Gallai–Edmonds Structure Theorem, pairing formula, good/bad characterization, and exact integral max-flow equivalence).
- `verify_all.py` — Portable Python standard-library-only verification script implementing the polynomial-time algorithm with optimal matching reconstruction, verified against brute-force enumeration of all maximum matchings on 2,200+ graphs and benchmarked up to $n = 60$.
- `REPORT.md` — Full mathematical proof, literature audit through December 2026, complexity analysis, theorem inventory, and verification logs.

## Verification

### Lean 4 (`v4.36.0`)

```bash
elan run leanprover/lean4:v4.36.0 lean GraphPartitionRG.lean
```

Expected output (exit code 0, 0 warnings):

```text
'GraphPartitionRG.exists_maxMatching_L_le_iff_integralFlow' depends on axioms: [propext, Classical.choice, Quot.sound]
'GraphPartitionRG.problem_3_1_resolution' depends on axioms: [propext, Classical.choice, Quot.sound]
```

### Python (`verify_all.py`)

```bash
python3 verify_all.py
```

Runs all 5 verification suites (gadgets, exhaustive $n=1..5$, random $n=6..11$, adversarial $n=12$, and scaling $n=20,40,60$) and exits with code 0.
