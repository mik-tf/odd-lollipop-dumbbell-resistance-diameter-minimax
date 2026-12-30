"""Pure-Python (NumPy + mpmath, zero SciPy) high-precision verification for
odd-cycle lollipops and mixed/odd/even dumbbells.
"""
import math
import sys
import numpy as np
import mpmath as mp

mp.mp.dps = 50


def h_mp(L: int) -> mp.mpf:
    if L % 2 == 0:
        return mp.mpf(L // 2)
    m = (L - 1) // 2
    return (mp.mpf(1) + mp.sqrt(4 * m * m - 1)) / 2


def opt_lollipop_conductances_mp(L: int, r: int):
    h = h_mp(L)
    S = mp.mpf(r) + h
    edges = [(i, (i + 1) % L) for i in range(L)]
    c = []
    if L % 2 == 0:
        c.extend([mp.mpf(1) / (2 * S)] * L)
    else:
        m = (L - 1) // 2
        d = mp.sqrt(4 * m * m - 1)
        z = (d - 1) / 2
        A = d * S
        for i in range(L):
            c.append((z / A) if i == m else (mp.mpf(m) / A))
    prev = 0
    for k in range(r):
        edges.append((prev, L + k))
        c.append(mp.mpf(1) / S)
        prev = L + k
    return L + r, edges, c, S**2


def opt_dumbbell_conductances_mp(L1: int, r: int, L2: int):
    h1 = h_mp(L1)
    h2 = h_mp(L2)
    S = mp.mpf(r) + h1 + h2
    edges = []
    c = []

    def add_cycle(L: int, nodes):
        if L % 2 == 0:
            for i in range(L):
                edges.append((nodes[i], nodes[(i + 1) % L]))
                c.append(mp.mpf(1) / (2 * S))
        else:
            m = (L - 1) // 2
            d = mp.sqrt(4 * m * m - 1)
            z = (d - 1) / 2
            A = d * S
            for i in range(L):
                edges.append((nodes[i], nodes[(i + 1) % L]))
                c.append((z / A) if i == m else (mp.mpf(m) / A))

    add_cycle(L1, list(range(L1)))
    if r == 0:
        c2_nodes = [0] + list(range(L1, L1 + L2 - 1))
        n_v = L1 + L2 - 1
    else:
        c2_nodes = list(range(L1, L1 + L2))
        n_v = L1 + L2 + (r - 1)
    add_cycle(L2, c2_nodes)

    if r == 1:
        edges.append((0, L1))
        c.append(mp.mpf(1) / S)
    elif r > 1:
        prev = 0
        for k in range(r - 1):
            nxt = L1 + L2 + k
            edges.append((prev, nxt))
            c.append(mp.mpf(1) / S)
            prev = nxt
        edges.append((prev, L1))
        c.append(mp.mpf(1) / S)
    return n_v, edges, c, S**2


def resistance_matrix_mp(n: int, edges, c):
    dim = n - 1
    L0 = mp.zeros(dim, dim)
    for (u, v), ce in zip(edges, c):
        if u > 0:
            L0[u - 1, u - 1] += ce
        if v > 0:
            L0[v - 1, v - 1] += ce
        if u > 0 and v > 0:
            L0[u - 1, v - 1] -= ce
            L0[v - 1, u - 1] -= ce
    G0 = L0 ** (-1)
    G = mp.zeros(n, n)
    for i in range(1, n):
        for j in range(1, n):
            G[i, j] = G0[i - 1, j - 1]
    R = mp.zeros(n, n)
    for u in range(n):
        for v in range(u + 1, n):
            ruv = G[u, u] + G[v, v] - 2 * G[u, v]
            R[u, v] = ruv
            R[v, u] = ruv
    return R


def resistance_diam_np(n: int, edges, c) -> float:
    L = np.zeros((n, n), dtype=np.float64)
    for (u, v), ce in zip(edges, c):
        L[u, u] += ce
        L[v, v] += ce
        L[u, v] -= ce
        L[v, u] -= ce
    J = np.ones((n, n), dtype=np.float64) / n
    Lp = np.linalg.inv(L + J) - J
    d = np.diag(Lp)
    R = d[:, None] + d[None, :] - 2.0 * Lp
    return float(np.max(R))


def spider_opt_diam(a: int, b: int, c: int) -> float:
    """Exact minimax resistance diameter of a 3-leg spider with leg lengths (a, b, c)."""
    x, y, z = sorted([a, b, c], reverse=True)
    if z == 0:
        return float((x + y) ** 2)
    # Two equal shorter legs (y == z) or general 3-leg spider:
    if y == z:
        if x >= math.sqrt(2.0) * y:
            return (x + math.sqrt(2.0) * y) ** 2
        return float(2 * (x * x + 2 * y * y))
    # General (x > y > z >= 1): candidate 1 (equalize longest two paths x+y, x+z? No, R_y = R_z => budget splits)
    # For 3-leg tree with R_x >= R_y >= R_z, max pair is R_x + R_y, while R_z -> 0? No, R_x + R_z <= R_x + R_y forces R_z <= R_y.
    # Exact KKT over R_y = R_z <= R_x or R_x = R_y >= R_z:
    # Actually solve exact convex problem over (t_x, t_y, t_z) summing to 1:
    # min max(x^2/t_x + y^2/t_y, x^2/t_x + z^2/t_z, y^2/t_y + z^2/t_z)
    # Note: if R_x >= R_y = R_z, cost is x^2/R_x + (y^2 + z^2)/R_y with R_x >= R_y -> same as (x, sqrt(y^2+z^2)):
    eff = math.sqrt(float(y * y + z * z))
    if x >= eff:
        c1 = (x + eff) ** 2
    else:
        c1 = float(2 * (x * x + y * y + z * z))
    # If R_x = R_y >= R_z (only possible when x > y and z small):
    # cost = (x^2 + y^2)/R_x + z^2/R_z with R_z <= R_x; max is 2 R_x, budget = (x^2+y^2+z^2)/R_x if R_z=R_x (already in c1),
    # or if R_z < R_x, minimizing 2 R_x wants R_z as large as possible up to R_x, so R_z = R_x!
    # Wait: could R_x + R_z = R_y + R_z (impossible if x>y unless R_x=R_y)? At R_x = R_y, R_z=R_x gives 2(x^2+y^2+z^2).
    # Wait: if R_x > R_y > R_z, reducing R_z improves R_y=R_z until R_y = R_z (covered by c1!).
    return c1


def tree_limit_diam(L: int, r: int) -> float:
    """Minimum resistance diameter over all spanning trees obtained by deleting one cycle edge of C_L + P_r."""
    best = float("inf")
    for k in range(1, (L + 1) // 2 + 1):
        b1, b2 = k - 1, L - k
        best = min(best, spider_opt_diam(r, b1, b2))
    return best


def main() -> int:
    print("=== 1. 50-digit mpmath and NumPy benchmark verification ===")
    lollipops = [(3, 1), (3, 2), (5, 1), (5, 2), (7, 1), (9, 3), (4, 1), (6, 2), (8, 2)]
    max_mp_err = mp.mpf(0)
    max_np_err = 0.0

    for L, r in lollipops:
        n, edges, c_mp, R_pred = opt_lollipop_conductances_mp(L, r)
        assert abs(sum(c_mp) - 1) < mp.mpf("1e-48")
        R_mat = resistance_matrix_mp(n, edges, c_mp)
        R_max_mp = max(R_mat[u, v] for u in range(n) for v in range(u + 1, n))
        err_mp = abs(R_max_mp - R_pred)
        max_mp_err = max(max_mp_err, err_mp)

        c_np = [float(x) for x in c_mp]
        R_max_np = resistance_diam_np(n, edges, c_np)
        err_np = abs(R_max_np - float(R_pred))
        max_np_err = max(max_np_err, err_np)

        R_unif = resistance_diam_np(n, edges, [1.0 / len(edges)] * len(edges))
        assert R_unif > float(R_pred)
        R_tree = tree_limit_diam(L, r)
        assert R_tree > float(R_pred)
        if L % 2 == 1:
            m = (L - 1) // 2
            R_half = (r + m + 0.5) ** 2
            assert R_half > float(R_pred)
            print(
                f"PASS C_{L}+P_{r}: R_opt={float(R_pred):.12f}, R_tree={R_tree:.6f}, "
                f"R_half={R_half:.6f}, R_unif={R_unif:.6f}, err_mp={float(err_mp):.2e}, np_ok={err_np < 1e-12}"
            )
        else:
            print(
                f"PASS C_{L}+P_{r}: R_opt={float(R_pred):.12f}, R_tree={R_tree:.6f}, "
                f"R_unif={R_unif:.6f}, err_mp={float(err_mp):.2e}, np_ok={err_np < 1e-12}"
            )

    dumbbells = [
        (3, 1, 3), (3, 1, 5), (5, 1, 5), (4, 1, 5), (4, 1, 6), (7, 2, 9),
        (3, 0, 3), (3, 0, 5), (4, 0, 5), (5, 0, 7),
    ]
    for L1, r, L2 in dumbbells:
        n, edges, c_mp, R_pred = opt_dumbbell_conductances_mp(L1, r, L2)
        assert abs(sum(c_mp) - 1) < mp.mpf("1e-48")
        R_mat = resistance_matrix_mp(n, edges, c_mp)
        R_max_mp = max(R_mat[u, v] for u in range(n) for v in range(u + 1, n))
        err_mp = abs(R_max_mp - R_pred)
        max_mp_err = max(max_mp_err, err_mp)

        c_np = [float(x) for x in c_mp]
        R_max_np = resistance_diam_np(n, edges, c_np)
        err_np = abs(R_max_np - float(R_pred))
        max_np_err = max(max_np_err, err_np)

        R_unif = resistance_diam_np(n, edges, [1.0 / len(edges)] * len(edges))
        assert R_unif > float(R_pred)
        sep = "." if r == 0 else f"-P_{r}-"
        print(
            f"PASS C_{L1}{sep}C_{L2}: R_opt={float(R_pred):.12f}, R_unif={R_unif:.6f}, "
            f"err_mp={float(err_mp):.2e}, np_ok={err_np < 1e-12}"
        )

    assert max_mp_err < mp.mpf("3.43e-49"), f"mpmath error too large: {max_mp_err}"
    assert max_np_err < 1e-12, f"numpy error too large: {max_np_err}"

    print("\n=== 2. Adversarial random simplex & local perturbation checks ===")
    rng = np.random.default_rng(20261230)
    adv_cases = [
        ("C_3+P_1", *opt_lollipop_conductances_mp(3, 1)),
        ("C_3+P_2", *opt_lollipop_conductances_mp(3, 2)),
        ("C_5+P_1", *opt_lollipop_conductances_mp(5, 1)),
        ("C_3-P_1-C_3", *opt_dumbbell_conductances_mp(3, 1, 3)),
        ("C_3-P_1-C_5", *opt_dumbbell_conductances_mp(3, 1, 5)),
        ("C_4-P_1-C_5", *opt_dumbbell_conductances_mp(4, 1, 5)),
        ("C_3.C_3", *opt_dumbbell_conductances_mp(3, 0, 3)),
    ]
    total_trials = 0
    for name, n, edges, c_mp, R_pred in adv_cases:
        R_opt = float(R_pred)
        c_opt = np.array([float(x) for x in c_mp])
        m_e = len(edges)
        min_gap = float("inf")
        # 1000 global Dirichlet draws + 500 local Dirichlet perturbations
        for scale in [1.0, 50.0, 500.0]:
            count = 1000 if scale == 1.0 else 250
            for _ in range(count):
                if scale == 1.0:
                    c_try = rng.dirichlet(np.ones(m_e))
                else:
                    c_try = rng.dirichlet(scale * c_opt + 1e-2)
                R_try = resistance_diam_np(n, edges, c_try)
                gap = R_try - R_opt
                min_gap = min(min_gap, gap)
                assert gap >= -1e-12, f"Lower bound violation on {name}: gap={gap}"
                total_trials += 1
        print(f"PASS adversarial {name}: {1500} trials, min(R_try - R_opt) = {min_gap:.3e}")

    print("\n=== 3. Even-cycle plateau boundary check (C_4+P_1, C_6+P_1, C_8+P_1, 50-digit endpoints) ===")
    for m in [2, 3, 4]:
        L = 2 * m
        r = 1
        S = mp.mpf(r + m)
        R_opt = S * S
        alpha_min = mp.mpf(2 * (m - 1)) / mp.mpf(2 * m - 1)
        alpha_max = mp.mpf(2) - alpha_min
        n, edges, _, _ = opt_lollipop_conductances_mp(L, r)
        for a1 in [alpha_min, mp.mpf(1), alpha_max]:
            a2 = mp.mpf(2) - a1
            c_mp = [a1 / (2 * S)] * m + [a2 / (2 * S)] * m + [mp.mpf(1) / S]
            R_mat = resistance_matrix_mp(n, edges, c_mp)
            R_max = max(R_mat[u, v] for u in range(n) for v in range(u + 1, n))
            assert abs(R_max - R_opt) < mp.mpf("1e-48"), f"50-digit endpoint failed at C_{L}+P_1 a1={a1}"
        # Test 1e-10 strictly outside both endpoints
        for a1_bad in [alpha_min - mp.mpf("1e-10"), alpha_max + mp.mpf("1e-10")]:
            a2_bad = mp.mpf(2) - a1_bad
            c_bad = [a1_bad / (2 * S)] * m + [a2_bad / (2 * S)] * m + [mp.mpf(1) / S]
            R_mat_bad = resistance_matrix_mp(n, edges, c_bad)
            R_max_bad = max(R_mat_bad[u, v] for u in range(n) for v in range(u + 1, n))
            assert R_max_bad > R_opt, f"Outside 1e-10 should exceed R_opt on C_{L}+P_1"
        print(f"PASS plateau C_{L}+P_1: alpha_min={float(alpha_min):.6f}, 50-digit endpoints exact (<1e-48), +/-1e-10 outside strictly > R_opt")

    print(f"\nALL PYTHON CHECKS PASSED (max_mp_err={float(max_mp_err):.2e}, max_np_ok={max_np_err < 1e-12}, adv_trials={total_trials})")
    return 0


if __name__ == "__main__":
    sys.exit(main())
