#!/usr/bin/env python3
"""
Independent verification suite for the polynomial-time algorithm computing r(G)
(Problem 3.1 of Baogang Xu, "Graph Partitions: Recent Progresses and Some Open Problems",
Advances in Mathematics (China), Vol. 45, No. 1, 2016, pp. 1-20).

Uses only the Python standard library. Verifies:
  1. Unit tests on canonical graphs and key gadgets (including the 5-vertex bowtie,
     which is a non-clique factor-critical bad component, vs. C_5, which is good).
  2. Exhaustive verification against brute-force enumeration of ALL maximum matchings
     on all 1,099 labeled graphs with n in {1, 2, 3, 4, 5}.
  3. Random-graph verification against brute-force enumeration for n in {6..11}.
  4. Adversarial structured gadgets (bowties, odd cycles, A-vertices, C-components)
     for n = 12 against brute-force enumeration.
  5. Reconstruction of an explicit optimal maximum matching M* attaining r(M*) = r(G)
     on every single test case, plus polynomial-time scaling benchmarks for n = 20, 40, 60.
"""

from collections import defaultdict, deque
import random
import sys
import time


def build_adj(n, edges):
    adj = [set() for _ in range(n)]
    for u, v in edges:
        if u != v:
            adj[u].add(v)
            adj[v].add(u)
    return adj


def verify_matching(n, adj, M):
    used = set()
    for u, v in M:
        if not (0 <= u < n and 0 <= v < n and u != v):
            return False
        if v not in adj[u]:
            return False
        if u in used or v in used:
            return False
        used.add(u)
        used.add(v)
    return True


def free_neighbors(u, adj, M):
    f = []
    for x, y in M:
        in_x = x in adj[u]
        in_y = y in adj[u]
        if in_x and not in_y:
            f.append(x)
        elif in_y and not in_x:
            f.append(y)
    return frozenset(f)


def r_of_matching(n, adj, M):
    matched = set()
    for x, y in M:
        matched.add(x)
        matched.add(y)
    unmatched = [v for v in range(n) if v not in matched]
    d = len(unmatched)
    if d <= 1:
        return 0
    counts = defaultdict(int)
    for u in unmatched:
        counts[free_neighbors(u, adj, M)] += 1
    max_class = max(counts.values())
    return min(d // 2, d - max_class)


def all_max_matchings(n, adj):
    """Brute-force enumerate all maximum matchings of (0..n-1, adj)."""
    best_size = 0
    best_matchings = []

    def bt(idx, used, cur):
        nonlocal best_size, best_matchings
        rem = (n - bin(used).count("1")) // 2
        if len(cur) + rem < best_size:
            return
        if idx == n:
            if len(cur) > best_size:
                best_size = len(cur)
                best_matchings = [list(cur)]
            elif len(cur) == best_size:
                best_matchings.append(list(cur))
            return
        if (used >> idx) & 1:
            bt(idx + 1, used, cur)
            return
        for v in sorted(adj[idx]):
            if v > idx and not ((used >> v) & 1):
                cur.append((idx, v))
                bt(idx + 1, used | (1 << idx) | (1 << v), cur)
                cur.pop()
        bt(idx + 1, used, cur)

    bt(0, 0, [])
    return best_size, best_matchings


def brute_rG(n, edges):
    adj = build_adj(n, edges)
    beta, matchings = all_max_matchings(n, adj)
    best = 0
    for M in matchings:
        val = r_of_matching(n, adj, M)
        if val > best:
            best = val
    return beta, best


def edmonds_max_matching(n, adj_list):
    """Edmonds' blossom algorithm returning (size, mate_array)."""
    match = [-1] * n
    p = [-1] * n
    base = list(range(n))

    def lca(a, b):
        used = [False] * n
        while True:
            a = base[a]
            used[a] = True
            if match[a] == -1:
                break
            a = p[match[a]]
        while True:
            b = base[b]
            if used[b]:
                return b
            b = p[match[b]]

    def mark_path(v, b, children, blossom):
        while base[v] != b:
            blossom[base[v]] = blossom[base[match[v]]] = True
            p[v] = children
            children = match[v]
            v = p[match[v]]

    def find_path(root):
        used = [False] * n
        for i in range(n):
            p[i] = -1
            base[i] = i
        used[root] = True
        q = deque([root])
        while q:
            v = q.popleft()
            for to in adj_list[v]:
                if base[v] == base[to] or match[v] == to:
                    continue
                if to == root or (match[to] != -1 and p[match[to]] != -1):
                    curbase = lca(v, to)
                    blossom = [False] * n
                    mark_path(v, curbase, to, blossom)
                    mark_path(to, curbase, v, blossom)
                    for i in range(n):
                        if blossom[base[i]]:
                            base[i] = curbase
                            if not used[i]:
                                used[i] = True
                                q.append(i)
                elif p[to] == -1:
                    p[to] = v
                    if match[to] == -1:
                        return to
                    to2 = match[to]
                    used[to2] = True
                    q.append(to2)
        return -1

    for i in range(n):
        if match[i] == -1:
            v = find_path(i)
            while v != -1:
                pv = p[v]
                ppv = match[pv]
                match[v] = pv
                match[pv] = v
                v = ppv

    size = sum(1 for x in match if x != -1) // 2
    return size, match


def perfect_matching_on(verts, adj):
    """Returns a list of edges forming a perfect matching on verts, or None."""
    k = len(verts)
    if k == 0:
        return []
    if k % 2 == 1:
        return None
    idx = {v: i for i, v in enumerate(verts)}
    vset = set(verts)
    sub_adj = [[] for _ in range(k)]
    for i, v in enumerate(verts):
        for w in adj[v]:
            if w in vset:
                sub_adj[i].append(idx[w])
    sz, mate = edmonds_max_matching(k, sub_adj)
    if 2 * sz != k:
        return None
    edges = []
    for i in range(k):
        if mate[i] > i:
            edges.append((verts[i], verts[mate[i]]))
    return edges


def edmonds_karp(num_nodes, cap, s, t):
    """Edmonds-Karp max-flow returning (flow_value, flow_matrix)."""
    res = [row[:] for row in cap]
    flow_mat = [[0] * num_nodes for _ in range(num_nodes)]
    total = 0
    while True:
        parent = [-1] * num_nodes
        parent[s] = s
        q = deque([s])
        while q and parent[t] == -1:
            u = q.popleft()
            for v in range(num_nodes):
                if parent[v] == -1 and res[u][v] > 0:
                    parent[v] = u
                    q.append(v)
        if parent[t] == -1:
            break
        push = 10**9
        v = t
        while v != s:
            u = parent[v]
            if res[u][v] < push:
                push = res[u][v]
            v = u
        v = t
        while v != s:
            u = parent[v]
            res[u][v] -= push
            res[v][u] += push
            flow_mat[u][v] += push
            flow_mat[v][u] -= push
            v = u
        total += push
    return total, flow_mat


def find_good_witness(K, adj):
    """
    Returns (u, x, y, pm_rest) if factor-critical component K is good, else None.
    Here x-y is an edge in K, u is adjacent to exactly one of {x, y}, and pm_rest
    is a perfect matching of K \\ {u, x, y}.
    """
    if len(K) < 3:
        return None
    Kset = set(K)
    for u in K:
        for x in K:
            if x == u:
                continue
            for y in adj[x]:
                if y in Kset and y > x and y != u:
                    if (x in adj[u]) != (y in adj[u]):
                        rem = [w for w in K if w != u and w != x and w != y]
                        pm = perfect_matching_on(rem, adj)
                        if pm is not None:
                            return (u, x, y, pm)
    return None


def poly_rG_with_matching(n, edges):
    """
    Strongly polynomial-time algorithm for Problem 3.1 (Xu 2016).
    Returns (beta, r_val, M_opt, info) where M_opt is an explicit maximum matching
    attaining r(M_opt) == r_val.
    """
    adj = build_adj(n, edges)
    adj_list = [sorted(a) for a in adj]
    beta, mate0 = edmonds_max_matching(n, adj_list)
    d = n - 2 * beta
    if d <= 1:
        M0 = [(i, mate0[i]) for i in range(n) if mate0[i] > i]
        return beta, 0, M0, {"D": set(), "A": set(), "comps": [], "is_good": []}

    # Step 1: Gallai-Edmonds decomposition (D, A, C)
    D = set()
    for v in range(n):
        verts = [u for u in range(n) if u != v]
        idx = {u: i for i, u in enumerate(verts)}
        sub_adj = [[] for _ in range(n - 1)]
        for i, u in enumerate(verts):
            for w in adj[u]:
                if w != v:
                    sub_adj[i].append(idx[w])
        sz, _ = edmonds_max_matching(n - 1, sub_adj)
        if sz == beta:
            D.add(v)
    A = {v for v in range(n) if v not in D and any(w in D for w in adj[v])}
    C = [v for v in range(n) if v not in D and v not in A]

    # Connected components of G[D]
    visited = set()
    comps = []
    for v in sorted(D):
        if v not in visited:
            comp = []
            q = deque([v])
            visited.add(v)
            while q:
                x = q.popleft()
                comp.append(x)
                for w in adj[x]:
                    if w in D and w not in visited:
                        visited.add(w)
                        q.append(w)
            comps.append(comp)

    assert len(comps) - len(A) == d, f"Gallai-Edmonds deficiency mismatch: {len(comps)} - {len(A)} != {d}"

    # Step 2: Classify each component K as good or bad
    good_witnesses = []
    sigs = []
    for K in comps:
        w = find_good_witness(K, adj)
        good_witnesses.append(w)
        if w is None:
            sigs.append({frozenset(adj[u] & A) for u in K})
        else:
            sigs.append(set())

    is_good = [w is not None for w in good_witnesses]

    # Step 3: Flow network N(G, L)
    all_sigs = sorted(set().union(*sigs) if sigs else set(), key=lambda fs: sorted(fs))
    sig_to_id = {fs: i for i, fs in enumerate(all_sigs)}
    A_list = sorted(A)
    A_to_id = {a: i for i, a in enumerate(A_list)}

    m = len(comps)
    a_cnt = len(A_list)
    q_cnt = len(all_sigs)
    s_node = 0
    g_node = 1 + m + a_cnt + q_cnt
    w_node = g_node + 1
    t_node = w_node + 1
    num_nodes = t_node + 1

    def solve_flow(L):
        cap = [[0] * num_nodes for _ in range(num_nodes)]
        for i, K in enumerate(comps):
            k_node = 1 + i
            cap[s_node][k_node] = 1
            for u in K:
                for nb in adj[u]:
                    if nb in A_to_id:
                        cap[k_node][1 + m + A_to_id[nb]] = 1
            if is_good[i]:
                cap[k_node][g_node] = 1
            else:
                for fs in sigs[i]:
                    cap[k_node][1 + m + a_cnt + sig_to_id[fs]] = 1
        for j in range(a_cnt):
            cap[1 + m + j][t_node] = 1
        for j in range(q_cnt):
            cap[1 + m + a_cnt + j][w_node] = L
        cap[g_node][w_node] = d
        cap[w_node][t_node] = d
        return edmonds_karp(num_nodes, cap, s_node, t_node)

    # Binary search for minimum feasible L in [1..d]
    lo, hi = 1, d
    best_L = d
    best_flow_mat = None
    while lo <= hi:
        mid = (lo + hi) // 2
        val, fmat = solve_flow(mid)
        if val == m:
            best_L = mid
            best_flow_mat = fmat
            hi = mid - 1
        else:
            lo = mid + 1

    assert best_flow_mat is not None, "Flow feasibility failed for L = d"

    # Step 4: Reconstruct explicit optimal maximum matching M_opt
    M_opt = []
    pm_C = perfect_matching_on(C, adj)
    assert pm_C is not None, "C does not have a perfect matching"
    M_opt.extend(pm_C)

    for i, K in enumerate(comps):
        k_node = 1 + i
        routed = False
        # Check if routed to some a in A
        for j, a in enumerate(A_list):
            if best_flow_mat[k_node][1 + m + j] == 1:
                u = next(x for x in K if a in adj[x])
                M_opt.append((u, a))
                pm = perfect_matching_on([x for x in K if x != u], adj)
                assert pm is not None, "Factor-critical component missing perfect matching"
                M_opt.extend(pm)
                routed = True
                break
        if routed:
            continue
        # Check if routed to good sink
        if best_flow_mat[k_node][g_node] == 1:
            u, x, y, pm_rest = good_witnesses[i]
            M_opt.append((x, y))
            M_opt.extend(pm_rest)
            routed = True
        else:
            # Routed to some signature node S
            for j, fs in enumerate(all_sigs):
                if best_flow_mat[k_node][1 + m + a_cnt + j] == 1:
                    u = next(x for x in K if frozenset(adj[x] & A) == fs)
                    pm = perfect_matching_on([x for x in K if x != u], adj)
                    assert pm is not None, "Factor-critical component missing perfect matching"
                    M_opt.extend(pm)
                    routed = True
                    break
        assert routed, f"Component {i} was not routed in integral max-flow"

    r_val = min(d // 2, d - best_L)
    info = {"D": D, "A": A, "comps": comps, "is_good": is_good, "best_L": best_L}
    return beta, r_val, M_opt, info


def check_instance(n, edges, compare_brute=True):
    adj = build_adj(n, edges)
    beta, r_val, M_opt, info = poly_rG_with_matching(n, edges)
    assert verify_matching(n, adj, M_opt), f"Invalid matching reconstructed for n={n}"
    assert len(M_opt) == beta, f"Matching size {len(M_opt)} != beta={beta}"
    r_actual = r_of_matching(n, adj, M_opt)
    assert r_actual == r_val, f"Reconstructed matching attains r={r_actual} != r_val={r_val}"
    if compare_brute:
        b_brute, r_brute = brute_rG(n, edges)
        assert beta == b_brute, f"beta mismatch: poly={beta} vs brute={b_brute}"
        assert r_val == r_brute, f"r(G) mismatch: poly={r_val} vs brute={r_brute}"
    return beta, r_val, info


def run_suite_1_gadgets():
    print("[Suite 1] Unit tests and structural gadgets...")
    # 5-vertex bowtie: triangles (0,1,2) and (0,3,4)
    bowtie_edges = [(0, 1), (0, 2), (1, 2), (0, 3), (0, 4), (3, 4)]
    bowtie_adj = build_adj(5, bowtie_edges)
    assert find_good_witness(list(range(5)), bowtie_adj) is None, "Bowtie must be classified as BAD"

    # 5-cycle C_5
    c5_edges = [(0, 1), (1, 2), (2, 3), (3, 4), (4, 0)]
    c5_adj = build_adj(5, c5_edges)
    assert find_good_witness(list(range(5)), c5_adj) is not None, "C_5 must be classified as GOOD"

    # Two disjoint bowties (n=10): both bad with empty A-signature -> r(G) = 0
    two_bowties = bowtie_edges + [(u + 5, v + 5) for u, v in bowtie_edges]
    beta, r_val, _ = check_instance(10, two_bowties, compare_brute=True)
    assert beta == 4 and r_val == 0, f"Two bowties expected (4, 0), got {(beta, r_val)}"

    # Two disjoint C_5 (n=10): both good -> r(G) = 1
    two_c5 = c5_edges + [(u + 5, v + 5) for u, v in c5_edges]
    beta, r_val, _ = check_instance(10, two_c5, compare_brute=True)
    assert beta == 4 and r_val == 1, f"Two C_5 expected (4, 1), got {(beta, r_val)}"

    # Canonical families
    for n in range(1, 9):
        check_instance(n, [], compare_brute=True)
        check_instance(n, [(i, j) for i in range(n) for j in range(i + 1, n)], compare_brute=True)
        if n >= 3:
            check_instance(n, [(i, (i + 1) % n) for i in range(n)], compare_brute=True)
        check_instance(n, [(0, i) for i in range(1, n)], compare_brute=True)
    print("  PASS: bowtie=bad, C_5=good, canonical families verified.")


def run_suite_2_exhaustive():
    print("[Suite 2] Exhaustive verification on all labeled graphs n = 1..5...")
    total = 0
    for n in range(1, 6):
        pairs = [(i, j) for i in range(n) for j in range(i + 1, n)]
        m = len(pairs)
        for mask in range(1 << m):
            edges = [pairs[k] for k in range(m) if (mask >> k) & 1]
            check_instance(n, edges, compare_brute=True)
            total += 1
    print(f"  PASS: {total} / {total} labeled graphs verified against brute force.")


def run_suite_3_random():
    print("[Suite 3] Random graph verification against brute force (n = 6..11)...")
    rng = random.Random(202604)
    total = 0
    for n in range(6, 12):
        trials = 200 if n <= 9 else 100
        for _ in range(trials):
            p = rng.choice([0.1, 0.2, 0.3, 0.5, 0.7, 0.85])
            edges = [(i, j) for i in range(n) for j in range(i + 1, n) if rng.random() < p]
            check_instance(n, edges, compare_brute=True)
            total += 1
    print(f"  PASS: {total} / {total} random graphs verified against brute force.")


def run_suite_4_adversarial():
    print("[Suite 4] Adversarial structured gadgets (n = 12) against brute force...")
    rng = random.Random(202605)
    total = 0
    for _ in range(60):
        # Two bowties + 1 A-vertex + 1 isolated/attached vertex
        edges = [
            (0, 1), (0, 2), (1, 2), (0, 3), (0, 4), (3, 4),
            (5, 6), (5, 7), (6, 7), (5, 8), (5, 9), (8, 9),
        ]
        for v in range(10):
            if rng.random() < 0.4:
                edges.append((v, 10))
        if rng.random() < 0.5:
            edges.append((10, 11))
        check_instance(12, edges, compare_brute=True)
        total += 1

    for _ in range(40):
        # Bowtie + C_5 + 2 extra vertices
        edges = [
            (0, 1), (0, 2), (1, 2), (0, 3), (0, 4), (3, 4),
            (5, 6), (6, 7), (7, 8), (8, 9), (9, 5),
        ]
        for v in range(10):
            if rng.random() < 0.35:
                edges.append((v, 10))
            if rng.random() < 0.35:
                edges.append((v, 11))
        if rng.random() < 0.5:
            edges.append((10, 11))
        check_instance(12, edges, compare_brute=True)
        total += 1

    print(f"  PASS: {total} / {total} adversarial structured gadgets verified.")


def run_suite_5_scaling():
    print("[Suite 5] Polynomial-time scaling & matching reconstruction (n = 20, 40, 60)...")
    rng = random.Random(202606)
    for n in (20, 40, 60):
        t0 = time.perf_counter()
        trials = 5 if n <= 40 else 3
        for _ in range(trials):
            p = rng.choice([0.08, 0.15, 0.25])
            edges = [(i, j) for i in range(n) for j in range(i + 1, n) if rng.random() < p]
            check_instance(n, edges, compare_brute=False)
        elapsed = time.perf_counter() - t0
        print(f"  PASS: n = {n:2d} ({trials} graphs, avg {elapsed / trials * 1000:.1f} ms/graph)")


def main():
    t_start = time.perf_counter()
    run_suite_1_gadgets()
    run_suite_2_exhaustive()
    run_suite_3_random()
    run_suite_4_adversarial()
    run_suite_5_scaling()
    elapsed = time.perf_counter() - t_start
    print(f"\nALL VERIFICATION SUITES PASSED ({elapsed:.2f} s total).")
    return 0


if __name__ == "__main__":
    sys.exit(main())
