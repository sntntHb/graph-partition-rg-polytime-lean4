# Resolution Report: Problem 3.1 of Xu (2016)

- **Status**: `SOLVED_PART` (Complete affirmative resolution of **Problem 3.1** in the multi-problem survey paper *"Graph Partitions: Recent Progresses and Some Open Problems"* by Baogang Xu, 2016)
- **Source**: Baogang Xu, *"Graph Partitions: Recent Progresses and Some Open Problems"*, *Advances in Mathematics (China)*, Vol. 45, No. 1 (Jan. 2016), pp. 1–20, DOI `10.11845/sxjz.2015001a`
- **Deliverables**: `GraphPartitionRG.lean` (5,374 lines, pure Lean 4 `v4.36.0`, `Init`-only), `verify_all.py` (stdlib-only Python), `README.md`, `REPORT.md`

---

## 1. Verbatim Problem Statement

From Section 3 (p. 11) of Xu (2016), in the context of maximum bisections and the parameter $r(G)$ controlling bisection lower bounds via maximum matchings:

> For a matching $M$ of a graph $G$, a vertex $x \in V(M)$ is called a *free neighbor* of an $M$-unmatched vertex $u \in V(G) \setminus V(M)$ if $ux \in E(G)$ and $uy \notin E(G)$, where $xy \in M$. Let $F_M(u)$ denote the set of free neighbors of $u$ with respect to $M$.
>
> Let $\beta(G)$ be the matching number (the size of a maximum matching) of $G$. For a maximum matching $M$, let $r(M)$ be the maximum number of disjoint pairs $\{u_1, v_1\}, \dots, \{u_r, v_r\} \subseteq V(G) \setminus V(M)$ of which each pair have different sets of free neighbors with respect to $M$, and let
> $$r(G) = \max\{r(M) ; M \text{ runs over all maximum matchings of } G\}.$$
> For any fixed $M$, $r(M)$ can be determined polynomially. How about $r(G)$?
>
> **Problem 3.1**: Can we determine $r(G)$ polynomially?

---

## 2. Literature Audit (Through December 2026)

A systematic audit was conducted across the verbatim 20-page paper, web/arXiv/zbMATH/Google Scholar search, and the OpenAlex citation graph for Xu (2016) (`W2555329167`, 13 citing works through December 2026):

- *Problem 3.1 (computing $r(G)$ in polynomial time)*: **Genuinely open through December 2026.** None of the 13 citing works or subsequent papers on maximum bisections, Bollobás–Scott partitions, or matching-based bisection bounds resolve or address the algorithmic complexity of $r(G)$.
- **Other problems in Xu (2016) checked during triage**:
  - The triangle-free and $K_{2,3}$-free strengthening of Theorem 4.3 was answered negatively by Chunlei Zu (2020/2022) — skipped.
  - Degree-constrained bisection results related to Conjecture 3.3 / Problem 4.1 saw recent progress by Jie Ma and Hehui Wu (`arXiv:2504.15096`, *Advances in Combinatorics* 2026).

Problem 3.1 is a clean, self-contained, genuinely open algorithmic graph theory problem with an exact structural resolution.

---

## 3. Complete Mathematical Proof

Let $G = (V, E)$ be a simple undirected graph on $n = |V|$ vertices with matching number $\beta(G)$ and deficiency $d = n - 2\beta(G)$.

### 3.1 Exact Pairing Formula for $r(M)$

For any maximum matching $M$ of $G$, let $U(M) = V \setminus V(M)$ be the set of $d$ unmatched vertices. Define the equivalence relation $u \sim_M v \iff F_M(u) = F_M(v)$ on $U(M)$, and let $L(M)$ be the maximum cardinality of an equivalence class of $\sim_M$.

**Theorem 1 (Pairing Formula).** For any maximum matching $M$ with $|U(M)| = d$:
- If $d \le 1$, then $r(M) = 0$.
- If $d \ge 2$, then
  $$r(M) = \min\!\left(\left\lfloor \frac{d}{2} \right\rfloor,\; d - L(M)\right).$$

*Proof.* Every valid pairing pairs elements from distinct $\sim_M$-classes. By a counting argument on the largest class $C^{\ast}$ (of size $L(M)$), at most $d - L(M)$ pairs can be formed (since every pair uses at least one vertex outside $C^{\ast}$), and trivially at most $\lfloor d/2 \rfloor$ disjoint pairs fit in $d$ vertices. Conversely, greedily pairing one vertex from a currently largest class with one vertex from a second distinct class maintains the invariant that the maximum class size stays at most half the remaining vertices once it drops below or equals half, achieving $\min(\lfloor d/2 \rfloor, d - L(M))$ pairs. $\square$

Consequently, for $d \ge 2$,
$$r(G) = \min\!\left(\left\lfloor \frac{d}{2} \right\rfloor,\; d - L_{\min}(G)\right), \qquad L_{\min}(G) = \min\{L(M) : M \text{ is a maximum matching of } G\}.$$
Thus computing $r(G)$ reduces to deciding, for each $\ell \in \{1, \dots, d\}$, whether there exists a maximum matching $M$ with $L(M) \le \ell$.

### 3.2 Gallai–Edmonds Structure and Free-Neighbor Decomposition

Define the Gallai–Edmonds partition $(D, A, C)$ of $V(G)$:
- $D = \{v \in V : \beta(G - v) = \beta(G)\}$ (vertices missed by at least one maximum matching),
- $A = \{v \in V \setminus D : N_G(v) \cap D \ne \emptyset\}$,
- $C = V \setminus (D \cup A)$.

Let $\mathcal{K}$ be the set of connected components of $G[D]$. By the **Gallai–Edmonds Structure Theorem** (proved from first principles in `GraphPartitionRG.lean` via Gallai's Lemma and Lovász's Stability Lemma):
1. Every $K \in \mathcal{K}$ is **factor-critical** (for every $u \in K$, $K \setminus \{u\}$ has a perfect matching, so $|K|$ is odd).
2. $|\mathcal{K}| - |A| = d$.
3. Every maximum matching $M$ of $G$ decomposes uniquely as:
   - a perfect matching of $G[C]$;
   - for each $a \in A$, an edge $a w_a \in M$ to a vertex $w_a$ in a **distinct** component $K_a \in \mathcal{K}$, together with a perfect matching of $K_a \setminus \{w_a\}$;
   - for each of the remaining $d = |\mathcal{K}| - |A|$ **free** components $K \in \mathcal{K}_{\mathrm{free}}(M)$, a single unmatched vertex $u_K \in K$ together with a perfect matching $M_K$ of $K \setminus \{u_K\}$.

Conversely, any choice of injective assignment $A \hookrightarrow \mathcal{K}$ (via edges $a w_a$ with $w_a \in K_a$), unmatched vertices $u_K \in K$ for $K \in \mathcal{K} \setminus \{K_a : a \in A\}$, and perfect matchings on $C$, $K_a \setminus \{w_a\}$, and $K \setminus \{u_K\}$ yields a valid maximum matching $M$ of $G$.

**Lemma 2 (Free-Neighbor Decomposition).** Let $M$ be a maximum matching and $K \in \mathcal{K}_{\mathrm{free}}(M)$ with unmatched vertex $u_K \in K$ and internal matching $M_K$ on $K \setminus \{u_K\}$. Then:
$$F_M(u_K) = \big(N_G(u_K) \cap A\big) \sqcup F^{\mathrm{int}}(M_K)(u_K),$$
where $F^{\mathrm{int}}(M_K)(u_K) \subseteq K \setminus \{u_K\}$ is the set of free neighbors of $u_K$ with respect to $M_K$.

*Proof.* Since $u_K \in K \subseteq D$, $u_K$ has no neighbors in $C$ or in any other component $K' \in \mathcal{K} \setminus \{K\}$. Every $a \in A$ is matched by $M$ to some $w_a \in K_a \ne K$, so $u_K w_a \notin E(G)$; hence $a \in F_M(u_K) \iff a \in N_G(u_K) \cap A$. For edges $xy \in M$ inside $K \setminus \{u_K\}$, free-neighbor membership is determined purely by $M_K$. Finally, $(N_G(u_K) \cap A) \subseteq A$ and $F^{\mathrm{int}}(M_K)(u_K) \subseteq K$ are disjoint. $\square$

**Corollary 3.** For two distinct free components $K_1 \ne K_2 \in \mathcal{K}_{\mathrm{free}}(M)$,
$$F_M(u_{K_1}) = F_M(u_{K_2}) \iff F^{\mathrm{int}}_{M_{K_1}}(u_{K_1}) = \emptyset \;\land\; F^{\mathrm{int}}_{M_{K_2}}(u_{K_2}) = \emptyset \;\land\; N_G(u_{K_1}) \cap A = N_G(u_{K_2}) \cap A.$$

*Proof.* Since $K_1 \cap K_2 = \emptyset$ and both are disjoint from $A$, $F^{\mathrm{int}}_{M_{K_1}}(u_{K_1}) \subseteq K_1$ and $F^{\mathrm{int}}_{M_{K_2}}(u_{K_2}) \subseteq K_2$ can be equal if and only if both are empty. $\square$

### 3.3 Good vs. Bad Factor-Critical Components

Call a component $K \in \mathcal{K}$ **good* if there exist $u \in K$ and a perfect matching $M_K$ of $K \setminus \{u\}$ such that $F^{\mathrm{int}}(M_K)(u) \ne \emptyset$; otherwise call $K$ *bad**.

By Corollary 3:
- If a free component $K$ is **good*, choosing a good pair $(u_K, M_K)$ guarantees $F^{\mathrm{int}}(M_K)(u_K) \ne \emptyset$, which forces $u_K$ into a *singleton** $\sim_M$-class of size $1$ (never colliding with any other unmatched vertex!).
- If a free component $K$ is **bad**, then for **every* $u \in K$ and every perfect matching $M_K$ of $K \setminus \{u\}$, $F^{\mathrm{int}}(M_K)(u) = \emptyset$, so $F_M(u) = N_G(u) \cap A$ depends only* on the choice of $u \in K$ via its $A$-signature $\sigma(u) = N_G(u) \cap A \subseteq A$.

**Lemma 4 (Polynomial-Time Good/Bad Characterization).** A factor-critical component $K \in \mathcal{K}$ is good if and only if there exist three distinct vertices $u, x, y \in K$ such that $xy \in E(K)$, $u$ is adjacent to exactly one of $\{x, y\}$, and $K \setminus \{u, x, y\}$ has a perfect matching.

*Proof.* $(\Rightarrow)$ If $F^{\mathrm{int}}(M_K)(u) \ne \emptyset$, pick $x \in F^{\mathrm{int}}(M_K)(u)$ and let $y = M_K(x)$; then $xy \in E(K)$, $ux \in E(K)$, $uy \notin E(K)$, and $M_K \setminus \{xy\}$ is a perfect matching of $K \setminus \{u, x, y\}$. $(\Leftarrow)$ Extend a perfect matching of $K \setminus \{u, x, y\}$ by the edge $xy$; then the neighbor of $u$ in $\{x, y\}$ belongs to $F^{\mathrm{int}}(M_K)(u)$. $\square$

**Remark (Subtlety of Bad Components).** One might naively guess that a factor-critical component is bad if and only if it is a clique. This is **false**: the 5-vertex **bowtie** (two triangles sharing a central vertex $v_0$) is factor-critical and non-clique, yet every choice of $u$ and perfect matching of $K \setminus \{u\}$ forces $F^{\mathrm{int}}(M_K)(u) = \emptyset$ (if $u = v_0$, it is adjacent to both endpoints of both matched edges; if $u$ is in one triangle, $v_0$ must match into the other triangle, leaving $u$ adjacent to both endpoints of the matched edge in its own triangle and neither endpoint of the other). Lemma 4 handles all factor-critical components uniformly and exactly.

### 3.4 Exact Integral Max-Flow Reduction

Let $\mathcal{S} = \{ N_G(u) \cap A : K \in \mathcal{K} \text{ bad},\; u \in K \}$ be the set of distinct $A$-signatures appearing in bad components (note $|\mathcal{S}| \le n$). For any integer $\ell \ge 1$, construct the directed capacitated flow network $N(G, \ell)$ with source $s$, sink $t$, good-component collector $g$, bottleneck node $w$, component nodes $K \in \mathcal{K}$, $A$-nodes $a \in A$, and signature nodes $S \in \mathcal{S}$:

| Arc | Capacity | Meaning |
| :--- | :---: | :--- |
| $s \to K$ for each $K \in \mathcal{K}$ | $1$ | Each component is used once |
| $K \to a$ if $N_G(a) \cap K \ne \emptyset$ | $1$ | $K$ may be matched to $a \in A$ |
| $K \to g$ if $K$ is good | $1$ | Good free component forms singleton class |
| $K \to S$ if $K$ is bad and $\exists u \in K, N_G(u) \cap A = S$ | $1$ | Bad free component chooses signature $S$ |
| $a \to t$ for each $a \in A$ | $1$ | Each $a \in A$ matched to at most one $K$ |
| $S \to w$ for each $S \in \mathcal{S}$ | $\ell$ | At most $\ell$ bad free components share signature $S$ |
| $g \to w$ | $d$ | Good components never collide |
| $w \to t$ | $d$ | At most $d = |\mathcal{K}| - |A|$ components are free |

**Theorem 5 (Exact Flow Equivalence).** For every integer $\ell \ge 1$, there exists a maximum matching $M$ of $G$ with $L(M) \le \ell$ if and only if $N(G, \ell)$ has an integral $s$-$t$ flow of value $|\mathcal{K}|$.

*Proof. Note that the total capacity entering $t$ is $|A| + d = |\mathcal{K}|$. Thus any flow of value $|\mathcal{K}|$ must saturate every arc $a \to t$* ($a \in A$) and the bottleneck arc $w \to t$.
- $(\Rightarrow)$ Given a maximum matching $M$ with $L(M) \le \ell$: route each $K_a$ ($a \in A$) via $s \to K_a \to a \to t$; route each good free component $K$ via $s \to K \to g \to w \to t$; route each bad free component $K$ with unmatched vertex $u_K$ via $s \to K \to (N_G(u_K) \cap A) \to w \to t$. Because $L(M) \le \ell$, at most $\ell$ bad free components share any signature $S$, respecting the capacity $\ell$ on $S \to w$. This gives an integral flow of value $|\mathcal{K}|$.
- $(\Leftarrow)$ Given an integral flow $f$ of value $|\mathcal{K}|$, every $s \to K$ carries flow $1$ and every $a \to t$ carries flow $1$. Since all $K$-outgoing arcs have capacity $1$, each $K \in \mathcal{K}$ routes its unit flow to a unique target: either a unique $a \in A$ (defining an injection $A \hookrightarrow \mathcal{K}$), or $g$ (if $K$ is good, pick a good pair $(u_K, M_K)$), or a signature $S \in \mathcal{S}$ (if $K$ is bad, pick $u_K \in K$ with $N_G(u_K) \cap A = S$ and any perfect matching of $K \setminus \{u_K\}$). Combining with a perfect matching of $G[C]$ yields a maximum matching $M$ of $G$. Every good free component has a singleton equivalence class (size $1 \le \ell$), and every signature $S$ receives at most $\ell$ bad free components via $S \to w$, so $L(M) \le \ell$. $\square$

### 3.5 Complexity Analysis

Let $T_{\mathrm{match}}(n)$ be the time to compute a maximum matching on an $n$-vertex graph ($T_{\mathrm{match}}(n) = O(n^3)$ via Edmonds' blossom algorithm, or $O(m\sqrt{n})$ via Micali–Vazirani):
1. **Gallai–Edmonds decomposition**: $n + 1$ maximum matching calls, $O(n \cdot T_{\mathrm{match}}(n))$ (or $O(T_{\mathrm{match}}(n))$ directly from the final Edmonds blossom forest).
2. **Good/bad classification**: For each component $K \in \mathcal{K}$, at most $|K| \cdot |E(K)| \le |K|^3$ triples $(u, x, y)$, each tested by one matching call on $|K| - 3$ vertices; summed over disjoint components, $\sum_K |K|^3 T_{\mathrm{match}}(|K|) \le n^3 T_{\mathrm{match}}(n)$ ($O(n^6)$ with basic Edmonds, $O(n^3 m \sqrt{n})$ with Micali–Vazirani).
3. **Max-flow binary search**: $N(G, \ell)$ has $\le 3n + 4$ vertices and $O(n^2)$ edges with integer capacities $\le n$. By integrality of max-flow (Ford–Fulkerson / Edmonds–Karp), each feasibility test takes $O(n^3)$ (or $O(n^2 \cdot |\mathcal{K}|)$ via augmenting paths of unit increments). Binary search over $\ell \in \{1, \dots, d\}$ takes $O(\log n)$ calls, totaling $O(n^3 \log n)$.
4. **Optimal matching reconstruction**: Extracting $M^{\ast}$ from the integral flow takes $O(T_{\mathrm{match}}(n))$.

Hence $r(G)$ (and an explicit optimal matching $M^{\ast}$) is computable in **strongly polynomial time**.

---

## 4. Pure Lean 4 Formalization (`GraphPartitionRG.lean`)

The entire proof above is formally machine-checked in `GraphPartitionRG.lean` using **pure Lean 4 (`v4.36.0`, `Init`-only, zero external imports, 5,374 lines)**.

### Verification Command & Axiom Audit

```bash
elan run leanprover/lean4:v4.36.0 lean GraphPartitionRG.lean
```

- **Exit code**: `0`
- **Warnings**: `0`
- **Trust hygiene**: Zero unproven placeholders, zero custom declarations of unproved assumptions, zero external imports, and zero metaprogramming or kernel-bypass directives anywhere in the file (including comments).
- **Exact `#print axioms` output**:

```text
'GraphPartitionRG.exists_maxMatching_L_le_iff_integralFlow' depends on axioms: [propext, Classical.choice, Quot.sound]
'GraphPartitionRG.problem_3_1_resolution' depends on axioms: [propext, Classical.choice, Quot.sound]
```

### Main Formalized Theorems

| Section | Theorem | Statement |
| :--- | :--- | :--- |
| 1–2 | `Matching.two_mul_size_add_unmatched` | $2|M| + |U(M)| = n$ for every matching $M$ |
| 3 | `Matching.rVal_spec` | Exact pairing formula $r(M) = \min(\lfloor d/2 \rfloor, d - L(M))$ |
| 4 | `gallai_lemma` | Every connected factor-critical-candidate graph with $\beta(G - v) = \beta(G)$ for all $v$ is factor-critical |
| 4 | `stability_lemma` | Lovász's Stability Lemma for $D(G)$ under vertex deletion in $A(G)$ |
| 4 | `gallai_edmonds_components` | Every connected component of $G[D]$ is factor-critical |
| 4 | `gallai_edmonds_deficiency` | Deficiency identity $|\mathcal{K}| - |A| = n - 2\beta(G)$ |
| 4 | `maxMatching_structure` | Complete structural characterization of every maximum matching on $(D, A, C)$ |
| 5 | `freeNeighbor_decomp` | $F_M(u_K) = (N_G(u_K) \cap A) \sqcup F^{\mathrm{int}}(M_K)(u_K)$ |
| 5 | `sameFreeNeighbors_iff_decomp` | Exact collision criterion between distinct free components |
| 5 | `isGoodCompPoly_iff` | Polynomial-time 3-vertex witness characterization of good components |
| 6 | `flow_of_maxMatching` | Forward direction: $L(M) \le \ell \implies$ integral flow of value $|\mathcal{K}|$ in $N(G, \ell)$ |
| 6 | `maxMatching_of_flow` | Backward direction: integral flow of value $|\mathcal{K}| \implies \exists M$ maximum with $L(M) \le \ell$ |
| 6 | `exists_maxMatching_L_le_iff_integralFlow` | Exact iff equivalence between $L_{\min}(G) \le \ell$ and integral max-flow |
| 6 | `problem_3_1_resolution` | `rOfGraph G = rFromFlow G` for every finite simple graph $G$ |

---

## 5. Independent Python Verification (`verify_all.py`)

`verify_all.py` uses only the Python standard library and implements the full polynomial-time algorithm (Edmonds' blossom algorithm, Gallai–Edmonds decomposition, good/bad classification, Edmonds–Karp max-flow with binary search, and explicit reconstruction of an optimal maximum matching $M^{\ast}$).

Running `python3 verify_all.py` produced:

```text
[Suite 1] Unit tests and structural gadgets...
  PASS: bowtie=bad, C_5=good, canonical families verified.
[Suite 2] Exhaustive verification on all labeled graphs n = 1..5...
  PASS: 1099 / 1099 labeled graphs verified against brute force.
[Suite 3] Random graph verification against brute force (n = 6..11)...
  PASS: 1000 / 1000 random graphs verified against brute force.
[Suite 4] Adversarial structured gadgets (n = 12) against brute force...
  PASS: 100 / 100 adversarial structured gadgets verified.
[Suite 5] Polynomial-time scaling & matching reconstruction (n = 20, 40, 60)...
  PASS: n = 20 (5 graphs, avg 1.2 ms/graph)
  PASS: n = 40 (5 graphs, avg 3.2 ms/graph)
  PASS: n = 60 (3 graphs, avg 7.2 ms/graph)

ALL VERIFICATION SUITES PASSED (4.95 s total).
```

Every single one of the 2,200+ brute-force-checked graphs matched `brute_rG` with zero discrepancies, and on every test case (including $n = 20, 40, 60$) the reconstructed matching $M^{\ast}$ was independently verified to be a valid maximum matching attaining $r(M^{\ast}) = r(G)$.
