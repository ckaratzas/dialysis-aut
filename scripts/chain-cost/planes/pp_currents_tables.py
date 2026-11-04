"""Join / meet tables of a projective plane from its incidence graph (shared by pp_currents.py, pp_exact_holes.py).
Points = the bipartition side of vertex 0. Returns N, q, J (point x point -> line, -1 on the diagonal), M (line x line ->
point, -1 on the diagonal), pid (graph vertex -> point index, -1 for lines)."""
import sys
import numpy as np

def load(p):
    """DIMACS graph file -> (n, sorted adjacency lists)."""
    n = 0; adj = None
    for l in open(p):
        if l.startswith('p'): n = int(l.split()[2]); adj = [[] for _ in range(n)]
        elif l.startswith('e'):
            a, b = map(int, l.split()[1:3]); adj[a-1].append(b-1); adj[b-1].append(a-1)
    return n, [sorted(set(a)) for a in adj]

def plane_tables(path):
    n, adj = load(path)
    side = [-1] * n; side[0] = 0; st = [0]
    while st:
        x = st.pop()
        for y in adj[x]:
            if side[y] < 0: side[y] = 1 - side[x]; st.append(y)
    P = [v for v in range(n) if side[v] == 0]; L = [v for v in range(n) if side[v] == 1]
    pi = {v: i for i, v in enumerate(P)}; li = {v: i for i, v in enumerate(L)}
    N = len(P); q = len(adj[P[0]]) - 1
    J = np.full((N, N), -1, dtype=np.int32); M = np.full((N, N), -1, dtype=np.int32)
    for l in L:
        a = np.array([pi[u] for u in adj[l]]); J[np.ix_(a, a)] = li[l]
    for p in P:
        a = np.array([li[u] for u in adj[p]]); M[np.ix_(a, a)] = pi[p]
    np.fill_diagonal(J, -1); np.fill_diagonal(M, -1)
    pid = [-1] * n
    for v, i in pi.items(): pid[v] = i
    return N, q, J, M, pid
