#!/usr/bin/env python3
r"""
Deterministic exact-arithmetic and numerical verification suite for version 3.0
extensions of "The Asymptotic Number of Triangle Decompositions of Nearly
Complete Graphs".

Checks verified:
1. Empty-host cubic pinning cancellation (Lemma 14.2) and 50-digit tilted-Poisson
   local-limit diagnostics up to h ~ N^{2/3 - eps} (Theorem 1.3):
   - Exact rational cancellation -1/3 + 1/2 - 1/6 = 0;
   - High-precision cumulant log Z_1(alpha), mean shift, and standardized shift.
2. Exact rational 3-GDD algebra on F = u K_g (Corollary 1.7):
   - Exact identity 2 c_4(u K_g) - d_4(u K_g) = 0;
   - Exact quadratic cancellation Phi_n^{(1),nonlog}(u K_g) = (g - 1) / 6;
   - Exact cubic coefficient Phi_n^{(2),lead}(u K_g) = -(g - 1)^3/(9n) + (g - 1)^2/(3n).
3. Exact finite regular-graph double counting (Theorem 1.4(d)):
   - Exhaustive enumeration on (n, f) = (6, 1) confirming
     sum_{F in G(6, 1)} TD(K_6 \ F) = |Omega(empty, 1)| = 30.
4. Exact rational Johnson-scheme inverse L_true^{-1} (Lemma 15.3) for n in {5, 6, 8, 10}.
5. Exact rational cancellation of R_L(i) and R_B(i, j) in the third-order
   compensated local law (Lemma 15.1) on an irregular, diamond-rich 10-vertex host.

Scope note: This script verifies finite algebraic identities and numerical
diagnostics only; it is not a proof of the asymptotic theorems.
"""

import itertools
import json
import math
import time
from fractions import Fraction

import mpmath
from mpmath import mp

mp.dps = 50


def check_pinning_cubic():
    """Verify exact cubic cancellation and tilted-Poisson LLT up to N^{2/3 - eps}."""
    # Fresh block increments: a = -h + O(X), b = -h^2/2 + O(hX), c = -h^3/3.
    # Leading h^3 coefficient in c + a*b + a^3/6:
    lead_h3 = Fraction(-1, 3) + Fraction(-1, 1) * Fraction(-1, 2) + Fraction(-1, 6)
    assert lead_h3 == 0

    rows = []
    for N, h in [(10001, 200), (50001, 650), (100001, 1200)]:
        N_m, h_m = mp.mpf(N), mp.mpf(h)
        alpha = 1 / (4 * N_m) + h_m / (4 * N_m * N_m)
        r0 = (N - 1) % 2
        lo = max(0, int(h - 12 * math.sqrt(h)))
        if lo % 2 != r0:
            lo += 1
        hi = int(h + 12 * math.sqrt(h))
        xs = list(range(lo, hi + 1, 2))
        log_p = [x * mp.log(h_m) - mp.loggamma(x + 1) - h_m + mp.log(2) for x in xs]
        Z0 = sum(mp.exp(lp) for lp in log_p)
        wt = [mp.exp(lp - alpha * (x - h_m) ** 2) for x, lp in zip(xs, log_p)]
        wt_sum = sum(wt)
        Z1 = wt_sum / Z0
        mu_tilt = sum((x - h_m) * w for x, w in zip(xs, wt)) / wt_sum
        var_tilt = sum(((x - h_m - mu_tilt) ** 2) * w for x, w in zip(xs, wt)) / wt_sum

        log_Z1_pred = -h_m / (4 * N_m) - 3 * h_m * h_m / (16 * N_m * N_m)
        N_log_Z1_err = abs(N_m * mp.log(Z1) - N_m * log_Z1_pred)
        scale_err = h_m / N_m + (h_m ** 3) / (N_m ** 2)
        mu_err = abs(mu_tilt - (-alpha * h_m))
        std_shift = float(N_m * abs(mu_tilt) / mp.sqrt(N_m * var_tilt))
        rows.append({
            "N": N,
            "h": h,
            "h_over_N23": float(h_m / (N_m ** mp.mpf("2/3"))),
            "N_log_Z1_err_ratio": float(N_log_Z1_err / scale_err),
            "mu_err_div_alpha2_h2": float(mu_err / ((alpha ** 2) * (h_m ** 2))),
            "std_shift_N_mu_over_sqrt_Nvar": std_shift,
            "sqrt_h_over_N": float(mp.sqrt(h_m / N_m)),
        })
        assert std_shift < 1.0
        assert float(N_log_Z1_err / scale_err) < 2.0
    return {"lead_h3_coeff": str(lead_h3), "tilted_poisson_rows": rows}


def check_gdd_exact():
    """Exact rational check of Phi_n^(1) and Phi_n^(2),lead on F = u K_g."""
    results = []
    for g, u in [(3, 100), (7, 200), (13, 500), (19, 1000)]:
        n = g * u
        a = g - 1
        m = Fraction(n * a, 2)
        d2 = Fraction(n * a * a, 1)
        d3 = Fraction(n * a ** 3, 1)
        dad = Fraction(n * a ** 3, 2)
        t3 = Fraction(n * a * (a - 1), 6)
        T_deg = Fraction(3 * a) * t3
        c4 = u * 3 * math.comb(g, 4)
        d4 = u * math.comb(g, 2) * math.comb(g - 2, 2)
        assert 2 * c4 - d4 == 0

        phi1_nonlog = d2 / (4 * n) - (m * m) / (3 * n * n) - t3 / n
        phi1_pred = Fraction(g - 1, 6)
        assert phi1_nonlog == phi1_pred

        phi2_lead = (
            d3 / (12 * n * n)
            + dad / (n * n)
            - Fraction(2 * c4 - d4, n * n)
            - T_deg / (n * n)
            - (m * d2) / (n ** 3)
            + (2 * m * t3) / (n ** 3)
            + (10 * m ** 3) / (9 * n ** 4)
        )
        phi2_pred = Fraction(-a ** 3, 9 * n) + Fraction(a ** 2, 3 * n)
        assert phi2_lead == phi2_pred

        results.append({
            "g": g,
            "u": u,
            "n": n,
            "two_c4_minus_d4": 2 * c4 - d4,
            "phi1_nonlog_exact": str(phi1_nonlog),
            "phi2_lead_exact": str(phi2_lead),
        })
    return results


def check_finite_regavg_double_counting():
    """Exact finite double-counting check on (n, f) = (6, 1)."""
    n = 6
    edges = list(itertools.combinations(range(n), 2))
    tris = list(itertools.combinations(range(n), 3))
    omega_count = 0
    by_F = {}
    for comb in itertools.combinations(tris, 4):
        used = set()
        ok = True
        for t in comb:
            te = [(t[0], t[1]), (t[0], t[2]), (t[1], t[2])]
            if any(e in used for e in te):
                ok = False
                break
            used.update(te)
        if not ok:
            continue
        leftover = tuple(sorted(set(edges) - used))
        deg = [0] * n
        for u, v in leftover:
            deg[u] += 1
            deg[v] += 1
        if all(d == 1 for d in deg):
            omega_count += 1
            by_F[leftover] = by_F.get(leftover, 0) + 1
    assert len(by_F) == 15
    assert all(v == 2 for v in by_F.values())
    assert omega_count == 30
    return {
        "n": 6,
        "f": 1,
        "num_regular_graphs": len(by_F),
        "TD_per_host": 2,
        "Omega_total": omega_count,
    }


def check_johnson_inverse_exact():
    """Exact rational check of L_true * L_true^{-1} = I (Lemma 15.3)."""
    checked = []
    for n in (5, 6, 8, 10):
        edges = list(itertools.combinations(range(n), 2))
        aQ = Fraction(n - 2, n - 4)
        bQ = Fraction(n - 2, 2 * (n - 3) * (n - 4))
        gQ = Fraction(2, 3 * (n - 3) * (n - 4))
        y = [Fraction((e[0] + 1) * (e[1] + 2), 1) for e in edges]
        su = [Fraction(0) for _ in range(n)]
        S_tot = Fraction(0)
        for idx, (u, v) in enumerate(edges):
            su[u] += y[idx]
            su[v] += y[idx]
            S_tot += y[idx]
        x = [
            aQ * y[idx] - bQ * (su[u] + su[v]) + gQ * S_tot
            for idx, (u, v) in enumerate(edges)
        ]
        sx = [Fraction(0) for _ in range(n)]
        for idx, (u, v) in enumerate(edges):
            sx[u] += x[idx]
            sx[v] += x[idx]
        for idx, (u, v) in enumerate(edges):
            lx = x[idx] + (sx[u] + sx[v] - 2 * x[idx]) / Fraction(n - 2)
            assert lx == y[idx]
        checked.append({"n": n, "edges": len(edges), "exact_rational_ok": True})
    return checked


def check_third_order_marginal_cancellation():
    """Exact rational cancellation of R_L(i) and R_B(i, j) in Lemma 15.1."""
    n = 10
    edges = [
        (0, 1), (0, 2), (1, 2),
        (0, 3), (1, 3),
        (2, 4), (3, 4),
        (4, 5), (5, 6), (4, 6),
        (0, 5), (1, 6), (3, 7), (7, 8), (8, 9), (6, 9), (2, 7),
    ]
    h = Fraction(17, 3)
    adj = [set() for _ in range(n)]
    for u, v in edges:
        adj[u].add(v)
        adj[v].add(u)

    phi = [Fraction(len(adj[v])) for v in range(n)]
    phibar = sum(phi) / Fraction(n)
    d2 = sum(p * p for p in phi)
    var_phi = d2 / Fraction(n) - phibar * phibar
    S = [sum(phi[l] for l in adj[v]) for v in range(n)]
    t3_v = [
        Fraction(sum(1 for x, y in itertools.combinations(adj[v], 2) if y in adj[x]))
        for v in range(n)
    ]
    t3_tot = sum(t3_v) / Fraction(3)

    def c_fn(u, v):
        return Fraction(len(adj[u] & adj[v]))

    def p3_fn(u, v):
        return Fraction(sum(1 for x in adj[u] for l in adj[v] if l in adj[x]))

    AB_sum = [phi[v] ** 2 / 2 - 2 * phi[v] * phibar + 2 * S[v] - 2 * t3_v[v] for v in range(n)]
    AB_diff = [-h * phi[v] for v in range(n)]
    A = [(AB_sum[v] + AB_diff[v]) / 2 for v in range(n)]
    B_wt = [(AB_sum[v] - AB_diff[v]) / 2 for v in range(n)]
    AB_bar = sum(AB_sum) / Fraction(n)
    A_bar = sum(A) / Fraction(n)
    B_bar = sum(B_wt) / Fraction(n)
    C_f = -AB_bar - var_phi / 2
    C_f_closed = -Fraction(3) * d2 / Fraction(n) + Fraction(5, 2) * phibar ** 2 + Fraction(6) * t3_tot / Fraction(n)
    assert C_f == C_f_closed
    C_b = 2 * C_f + 2 * B_bar - h ** 2 / 2 + h * phibar + var_phi / 2

    def W_fn(u, v):
        c = c_fn(u, v)
        com = adj[u] & adj[v]
        return (
            phi[u] * phi[v]
            - (phi[u] + phi[v]) * c
            + c * c / 2
            + (h + phibar) * c
            - sum(phi[l] for l in com)
            - 2 * p3_fn(u, v)
            + sum(c_fn(u, l) + c_fn(v, l) for l in com)
        )

    for i in range(n):
        R_L = -phi[i] ** 2 / 2 + phi[i] * phibar - 2 * S[i] + 2 * t3_v[i] + var_phi / 2
        psi2_L = AB_sum[i] + AB_bar + phi[i] * phibar + C_f
        assert R_L + psi2_L == 0

    nonedges_checked = 0
    for i in range(n):
        for j in range(i + 1, n):
            if j in adj[i]:
                continue
            c = c_fn(i, j)
            B_ij = phi[i] + phi[j] - c
            com = adj[i] & adj[j]
            R_B = (
                -B_ij ** 2 / 2
                + h ** 2 / 2
                + h * B_ij
                - h * phibar
                + B_ij * phibar
                - 2 * S[i]
                - 2 * S[j]
                + sum(phi[l] for l in com)
                + 2 * t3_v[i]
                + 2 * t3_v[j]
                + 2 * p3_fn(i, j)
                - sum(c_fn(i, l) + c_fn(j, l) for l in com)
                + var_phi / 2
            )
            psi2_B = 2 * (A[i] + A[j] + A_bar) + W_fn(i, j) + (phi[i] + phi[j]) * phibar + C_b
            assert R_B + psi2_B == 0
            nonedges_checked += 1

    return {
        "n": n,
        "edges": len(edges),
        "R_L_vertices_exact_zero": n,
        "R_B_nonedges_exact_zero": nonedges_checked,
    }


def main():
    t0 = time.time()
    out = {
        "pinning_cubic": check_pinning_cubic(),
        "gdd_exact": check_gdd_exact(),
        "regavg_finite": check_finite_regavg_double_counting(),
        "johnson_inverse_exact": check_johnson_inverse_exact(),
        "third_order_marginal_exact": check_third_order_marginal_cancellation(),
        "elapsed_sec": round(time.time() - t0, 3),
    }
    print(json.dumps(out, indent=2))
    print("\nALL VERSION 3.0 ALGEBRAIC & NUMERICAL CHECKS PASSED.")


if __name__ == "__main__":
    main()
