#!/usr/bin/env python3
"""Independent pure-stdlib adversarial verifier for FORM-21600 (arXiv:2602.05059, Problem 2):
Refutation of 'If L(G) is graceful, is G graceful?' via the minimal connected counterexample
G = K2^c + 2K2 (6 vertices, 10 edges) with graceful line graph L(G) (10 vertices, 24 edges).
"""

import itertools
import sys


G_N = 6
G_EDGES = [
    (0, 2), (0, 3), (0, 4), (0, 5),
    (1, 2), (1, 3), (1, 4), (1, 5),
    (2, 5), (3, 4),
]

# Explicit graceful labeling of L(G) (10 vertices, 24 edges)
L_LABELING = [22, 20, 15, 4, 0, 24, 23, 10, 19, 3]


def line_graph(n, edges):
    m = len(edges)
    le = []
    for i in range(m):
        u1, v1 = edges[i]
        for j in range(i + 1, m):
            u2, v2 = edges[j]
            if u1 == u2 or u1 == v2 or v1 == u2 or v1 == v2:
                le.append((i, j))
    return m, le


def is_connected(n, edges):
    if n <= 1:
        return True
    adj = [[] for _ in range(n)]
    for u, v in edges:
        adj[u].append(v)
        adj[v].append(u)
    vis = {0}
    stack = [0]
    while stack:
        x = stack.pop()
        for y in adj[x]:
            if y not in vis:
                vis.add(y)
                stack.append(y)
    return len(vis) == n


def is_graceful_labeling(n, edges, f):
    m = len(edges)
    if len(f) != n:
        return False
    if any(not (0 <= val <= m) for val in f):
        return False
    if len(set(f)) != n:
        return False
    diffs = [abs(f[u] - f[v]) for u, v in edges]
    return sorted(diffs) == list(range(1, m + 1))


def is_graceful_exhaustive(n, edges):
    m = len(edges)
    if m == 0:
        return list(range(n))
    if n > m + 1:
        return None
    deg = [0] * n
    for u, v in edges:
        deg[u] += 1
        deg[v] += 1
    if all(d % 2 == 0 for d in deg) and (m % 4 in (1, 2)):
        return None
    adj = [[] for _ in range(n)]
    for u, v in edges:
        adj[u].append(v)
        adj[v].append(u)
    labels = [-1] * n
    used_v = [False] * (m + 1)
    used_d = [False] * (m + 1)

    def bt(i):
        if i == n:
            return True
        for val in range(m + 1):
            if used_v[val]:
                continue
            ds = []
            ok = True
            for u in adj[i]:
                if u < i:
                    d = abs(val - labels[u])
                    if used_d[d] or d in ds:
                        ok = False
                        break
                    ds.append(d)
            if not ok:
                continue
            labels[i] = val
            used_v[val] = True
            for d in ds:
                used_d[d] = True
            if bt(i + 1):
                return True
            for d in ds:
                used_d[d] = False
            used_v[val] = False
            labels[i] = -1
        return False

    return list(labels) if bt(0) else None


def verify_counterexample():
    # 1. Simple and connected
    assert len(G_EDGES) == 10
    assert len(set(G_EDGES)) == 10
    assert all(0 <= u < v < G_N for u, v in G_EDGES)
    assert is_connected(G_N, G_EDGES)

    # Check 2-vertex-connectivity (removing any 1 vertex leaves a connected graph)
    for drop in range(G_N):
        rem = [v for v in range(G_N) if v != drop]
        idx = {v: i for i, v in enumerate(rem)}
        sub_e = [(idx[u], idx[v]) for u, v in G_EDGES if u in idx and v in idx]
        assert is_connected(len(rem), sub_e), f"Not 2-connected after dropping {drop}"

    # 2. Exhaustive non-gracefulness of G (no symmetry shortcut)
    assert is_graceful_exhaustive(G_N, G_EDGES) is None

    # 3. Verify L(G) has 10 vertices, 24 edges, is connected, and L_LABELING is graceful
    ln, le = line_graph(G_N, G_EDGES)
    assert ln == 10 and len(le) == 24
    assert is_connected(ln, le)
    assert is_graceful_labeling(ln, le, L_LABELING)
    print(f"[PASS] Counterexample G (n={G_N}, m={len(G_EDGES)}, 2-connected): not graceful; L(G) (n={ln}, m={len(le)}): graceful.")


def verify_eulerian_parity_invariance():
    # Verify for all even-degree graphs on n <= 6 that L(G) is even-degree and |E(L(G))| === |E(G)| (mod 4)
    checked = 0
    for n in range(1, 7):
        all_e = [(i, j) for i in range(n) for j in range(i + 1, n)]
        for mask in range(1 << len(all_e)):
            edges = [all_e[k] for k in range(len(all_e)) if (mask >> k) & 1]
            deg = [0] * n
            for u, v in edges:
                deg[u] += 1
                deg[v] += 1
            if all(d % 2 == 0 for d in deg):
                checked += 1
                ln, le = line_graph(n, edges)
                ldeg = [0] * ln
                for u, v in le:
                    ldeg[u] += 1
                    ldeg[v] += 1
                assert all(d % 2 == 0 for d in ldeg)
                assert len(le) % 4 == len(edges) % 4
    print(f"[PASS] Eulerian line-graph parity invariance verified on all {checked} labeled even-degree graphs (n <= 6).")


def verify_minimality_n_le_5():
    # Exhaustively verify no connected graph on n <= 5 is a counterexample
    total_conn = 0
    non_graceful_euler = 0
    for n in range(1, 6):
        all_e = [(i, j) for i in range(n) for j in range(i + 1, n)]
        for mask in range(1 << len(all_e)):
            edges = [all_e[k] for k in range(len(all_e)) if (mask >> k) & 1]
            if not is_connected(n, edges):
                continue
            total_conn += 1
            lab = is_graceful_exhaustive(n, edges)
            if lab is not None:
                assert is_graceful_labeling(n, edges, lab)
            else:
                deg = [0] * n
                for u, v in edges:
                    deg[u] += 1
                    deg[v] += 1
                assert all(d % 2 == 0 for d in deg) and (len(edges) % 4 in (1, 2))
                ln, le = line_graph(n, edges)
                ldeg = [0] * ln
                for u, v in le:
                    ldeg[u] += 1
                    ldeg[v] += 1
                assert all(d % 2 == 0 for d in ldeg) and (len(le) % 4 in (1, 2))
                non_graceful_euler += 1
    print(f"[PASS] Minimality for n <= 5: all {total_conn} labeled connected graphs checked ({non_graceful_euler} non-graceful, all Eulerian with m mod 4 in {{1,2}} -> L(G) also non-graceful).")


if __name__ == "__main__":
    verify_counterexample()
    verify_eulerian_parity_invariance()
    verify_minimality_n_le_5()
    print("ALL VERIFICATIONS PASSED")
