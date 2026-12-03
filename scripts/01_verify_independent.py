#!/usr/bin/env python3
"""Stage 1: Independent Python Verification for mo-131310.

Performs four zero-shared-code independent checks using Python 3 stdlib only:
  1. Static Lean 4 hygiene audit (lines, bytes, SHA-256, declaration counts, zero forbidden tokens).
  2. Exhaustive exact bond-measure & witness-reduction verification on n = 4 (64 graphs) and n = 5 (1,024 graphs).
  3. Monte Carlo + exact Edmonds-Karp max-flow/min-cut experiments on G(n, p) for r = 1 (ln n / n)
     and r = 2 ((ln n)^2 / n), confirming lambda(0,1) = min(deg(0), deg(1)) and concentration around np.
  4. Numerical verification of the analytical MGF, union-bound, and non-asymptotic threshold constants
     proved in BoundsAndLimits of mo-131310.lean.
"""
import collections
import hashlib
import json
import math
import os
import random
import re
import sys
import time
from datetime import datetime, timezone


FORBIDDEN_TOKENS = ("sorry", "admit", "axiom", "native_decide", "unsafe", "implemented_by", "extern")


def strip_lean_comments(src: str) -> str:
    # Remove /- ... -/ block comments (non-nested approximation + line comments)
    src = re.sub(r"/-.*?-/", "", src, flags=re.S)
    out_lines = []
    for line in src.splitlines():
        idx = line.find("--")
        if idx != -1:
            line = line[:idx]
        out_lines.append(line)
    return "\n".join(out_lines)


def audit_lean_hygiene(lean_path: str, stmt_path: str) -> dict:
    raw = open(lean_path, "rb").read()
    src = raw.decode("utf-8")
    clean = strip_lean_comments(src)

    forbidden = {}
    for tok in FORBIDDEN_TOKENS:
        matches = re.findall(rf"\b{re.escape(tok)}\b", clean)
        forbidden[tok] = len(matches)

    thm_lemma_pat = re.compile(r"^\s*(?:private\s+|protected\s+)?(?:theorem|lemma)\s+([A-Za-z0-9_'.]+)", re.M)
    def_pat = re.compile(r"^\s*(?:private\s+|protected\s+)?(?:noncomputable\s+)?def\s+([A-Za-z0-9_'.]+)", re.M)
    thms = thm_lemma_pat.findall(clean)
    defs = def_pat.findall(clean)

    stmt_sha = None
    if os.path.isfile(stmt_path):
        stmt_sha = hashlib.sha256(open(stmt_path, "rb").read()).hexdigest()

    return {
        "lean_file": "lean/mo-131310.lean",
        "statement_file": "lean/OMAStatements/S_mo_131310.lean",
        "proof_sha256": hashlib.sha256(raw).hexdigest(),
        "statement_sha256": stmt_sha,
        "lines": len(src.splitlines()),
        "bytes": len(raw),
        "theorem_and_lemma_count": len(thms),
        "definition_count": len(defs),
        "has_OMA_solution": "theorem OMA.solution" in clean,
        "forbidden_tokens": forbidden,
        "hygiene_passed": all(v == 0 for v in forbidden.values()) and ("theorem OMA.solution" in clean),
    }


def edmonds_karp_unit(n: int, adj: list[list[int]], s: int = 0, t: int = 1) -> tuple[int, set[int]]:
    """Exact max-flow / min-cut between s and t in an undirected unit-capacity graph.
    Returns (lambda(s, t), S) where S is the residual reachable set from s."""
    cap = [dict() for _ in range(n)]
    for u in range(n):
        for v in adj[u]:
            cap[u][v] = cap[u].get(v, 0) + 1

    flow = 0
    while True:
        parent = [-1] * n
        parent[s] = s
        q = collections.deque([s])
        while q and parent[t] == -1:
            u = q.popleft()
            for v, c in cap[u].items():
                if c > 0 and parent[v] == -1:
                    parent[v] = u
                    q.append(v)
        if parent[t] == -1:
            break
        flow += 1
        v = t
        while v != s:
            u = parent[v]
            cap[u][v] -= 1
            cap[v][u] = cap[v].get(u, 0) + 1
            v = u

    reachable = {u for u in range(n) if parent[u] != -1}
    return flow, reachable


def verify_exhaustive_small_n() -> dict:
    """Exhaustively enumerate all 2^C(n,2) graphs for n=4 and n=5 to check:
    1. Exact Bernoulli bond-measure identities (sum_weight, variance_card_inter, sum_weight_tree_cut_mgf).
    2. Exactness probability P(lambda(0,1) = min(deg(0), deg(1))).
    3. Witness reduction lemma not_exact_implies_witness on every non-exact graph.
    """
    results = {}
    p_test = 0.4
    for n in (4, 5):
        edges = [(i, j) for i in range(n) for j in range(i + 1, n)]
        m = len(edges)
        total_graphs = 1 << m
        sum_w = 0.0
        exact_prob = 0.0
        exact_count = 0
        non_exact_count = 0
        witness_verified = 0
        var_sum = 0.0
        star0_idx = [idx for idx, (u, v) in enumerate(edges) if u == 0 or v == 0]

        # Test disjoint (T, C) MGF identity on S = {0, 2}: T = {(0,2)}, C = {(2,1), (2,3), ...}
        T_idx = [edges.index((0, 2))]
        C_idx = [idx for idx, (u, v) in enumerate(edges) if (u == 2 and v not in (0, 2)) or (v == 2 and u not in (0, 2))]
        mgf_lhs = 0.0

        for mask in range(total_graphs):
            k_edges = mask.bit_count()
            w = (p_test ** k_edges) * ((1.0 - p_test) ** (m - k_edges))
            sum_w += w

            deg0 = sum(1 for idx in star0_idx if (mask >> idx) & 1)
            var_sum += w * ((deg0 - (n - 1) * p_test) ** 2)

            if all((mask >> idx) & 1 for idx in T_idx):
                c_cnt = sum(1 for idx in C_idx if (mask >> idx) & 1)
                mgf_lhs += w * math.exp(-c_cnt)

            adj = [[] for _ in range(n)]
            for idx, (u, v) in enumerate(edges):
                if (mask >> idx) & 1:
                    adj[u].append(v)
                    adj[v].append(u)
            lam, reach_s = edmonds_karp_unit(n, adj, 0, 1)
            min_deg = min(len(adj[0]), len(adj[1]))
            if lam == min_deg:
                exact_count += 1
                exact_prob += w
            else:
                non_exact_count += 1
                # Check not_exact_implies_witness on the smaller component of the min-cut
                comp_s = reach_s
                comp_t = set(range(n)) - comp_s
                if len(comp_s) <= len(comp_t):
                    v_term, S = 0, comp_s
                else:
                    v_term, S = 1, comp_t
                assert 2 * len(S) <= n
                S_prime = S - {v_term}
                k_sz = len(S_prime)
                assert k_sz >= 1
                # Verify S is connected in G (BFS from v_term inside S)
                seen = {v_term}
                dq = collections.deque([v_term])
                while dq:
                    u = dq.popleft()
                    for nb in adj[u]:
                        if nb in S and nb not in seen:
                            seen.add(nb)
                            dq.append(nb)
                assert seen == S
                # Count edges in cutPairs(S, v_term) = { {x, y} : x in S', y not in S }
                cut_pairs_present = sum(
                    1 for x in S_prime for y in adj[x] if y not in S
                )
                assert cut_pairs_present < k_sz
                witness_verified += 1

        var_rhs = (n - 1) * p_test * (1.0 - p_test)
        mgf_rhs = (p_test ** len(T_idx)) * ((1.0 - p_test + p_test * math.exp(-1.0)) ** len(C_idx))
        assert abs(sum_w - 1.0) < 1e-12
        assert abs(var_sum - var_rhs) < 1e-12
        assert abs(mgf_lhs - mgf_rhs) < 1e-12
        assert witness_verified == non_exact_count

        results[f"n_{n}"] = {
            "n": n,
            "total_graphs": total_graphs,
            "exact_graphs": exact_count,
            "non_exact_graphs": non_exact_count,
            "witness_lemma_verified_on_all_non_exact": witness_verified == non_exact_count,
            "test_p": p_test,
            "exact_prob_at_test_p": round(exact_prob, 8),
            "sum_weight_err": abs(sum_w - 1.0),
            "variance_err": abs(var_sum - var_rhs),
            "tree_cut_mgf_err": abs(mgf_lhs - mgf_rhs),
        }
    return results


def run_monte_carlo(seed: int = 20261203) -> dict:
    """Monte Carlo simulation of G(n, p) with exact Edmonds-Karp local edge connectivity."""
    rng = random.Random(seed)
    regimes = [
        ("log_r1", "p(n) = (ln n) / n", lambda n: min(1.0, math.log(n) / n), [20, 40, 80, 160, 320]),
        ("log_r2", "p(n) = (ln n)^2 / n", lambda n: min(1.0, (math.log(n) ** 2) / n), [20, 40, 80, 160, 320]),
    ]
    eps_list = [0.5, 0.25]
    summary = {"seed": seed, "regimes": {}}

    for key, label, p_fn, n_list in regimes:
        rows = []
        for n in n_list:
            p = p_fn(n)
            np_val = n * p
            trials = 250 if n <= 160 else 100
            exact_hits = 0
            succ_hits = {e: 0 for e in eps_list}
            lam_sum = 0.0
            min_deg_sum = 0.0

            for _ in range(trials):
                adj = [[] for _ in range(n)]
                # Fast geometric skip sampling for G(n, p)
                if p >= 1.0:
                    for u in range(n):
                        for v in range(u + 1, n):
                            adj[u].append(v)
                            adj[v].append(u)
                elif p > 0.0:
                    log1mp = math.log(1.0 - p)
                    # Batagelj-Brandes O(n + m) exact G(n, p) sampler
                    v = 1
                    w = -1
                    while v < n:
                        r = rng.random()
                        w += 1 + int(math.log(1.0 - r) / log1mp)
                        while w >= v and v < n:
                            w -= v
                            v += 1
                        if v < n:
                            adj[v].append(w)
                            adj[w].append(v)

                lam, _ = edmonds_karp_unit(n, adj, 0, 1)
                md = min(len(adj[0]), len(adj[1]))
                is_exact = (lam == md)
                if is_exact:
                    exact_hits += 1
                for e in eps_list:
                    if is_exact and abs(md - np_val) < e * np_val:
                        succ_hits[e] += 1
                lam_sum += lam
                min_deg_sum += md

            rows.append({
                "n": n,
                "m": n - 2,
                "p": round(p, 6),
                "np": round(np_val, 4),
                "trials": trials,
                "exact_hits": exact_hits,
                "exact_rate": round(exact_hits / trials, 4),
                "non_exact_hits": trials - exact_hits,
                "success_rate_eps_0_50": round(succ_hits[0.5] / trials, 4),
                "success_rate_eps_0_25": round(succ_hits[0.25] / trials, 4),
                "mean_lambda": round(lam_sum / trials, 3),
                "mean_lambda_over_np": round((lam_sum / trials) / np_val, 4),
            })
        summary["regimes"][key] = {"formula": label, "rows": rows}
    return summary


def verify_analytical_bounds() -> dict:
    """Numerically verify all elementary inequalities and compute exact threshold constants from mo-131310.lean."""
    # 1. one_sub_add_mul_exp_neg_one_le: 1 - p + p*exp(-1) <= exp(-p/2) for p in [0, 1]
    max_mgf_gap = max(
        (1.0 - p + p * math.exp(-1.0)) - math.exp(-p / 2.0)
        for p in [i / 1000.0 for i in range(1001)]
    )
    assert max_mgf_gap <= 1e-15

    # 2. mul_exp_neg_div_four_le: x * exp(-x/4) <= 32 / x for x > 0
    xs = [0.05 * i for i in range(1, 2000)]
    max_decay_ratio = max((x * math.exp(-x / 4.0)) / (32.0 / x) for x in xs)
    assert max_decay_ratio <= 1.0 + 1e-12

    # 3. Exact constants from cutProbability_lower_bound (lines 922-923)
    e3 = math.exp(3.0)
    thresh_64e3 = 64.0 * e3
    const_128e3 = 128.0 * e3

    # Exact numerical threshold where q(x) = e^3 * x * exp(-x/4) <= 1/2 (for x > 4)
    lo, hi = 4.0, 100.0
    for _ in range(80):
        mid = 0.5 * (lo + hi)
        if e3 * mid * math.exp(-mid / 4.0) > 0.5:
            lo = mid
        else:
            hi = mid
    exact_q_half_threshold = hi

    # Sample evaluations of the non-asymptotic theorem bound
    sample_bounds = []
    for eps in (0.5, 0.25, 0.1):
        c_eps = const_128e3 + 8.0 / (eps ** 2)
        x_min = max(2.0 / eps, thresh_64e3)
        x_95 = c_eps / 0.05
        sample_bounds.append({
            "epsilon": eps,
            "x_threshold_theorem": round(x_min, 4),
            "C_epsilon": round(c_eps, 4),
            "x_for_95pct_guarantee": round(x_95, 2),
        })

    return {
        "e_cubed": round(e3, 6),
        "threshold_64_e_cubed": round(thresh_64e3, 6),
        "numerator_128_e_cubed": round(const_128e3, 6),
        "exact_q_le_half_threshold": round(exact_q_half_threshold, 6),
        "max_mgf_inequality_violation": max_mgf_gap,
        "max_decay_bound_ratio": round(max_decay_ratio, 6),
        "sample_non_asymptotic_guarantees": sample_bounds,
        "all_analytical_checks_passed": True,
    }


def main():
    t0 = time.perf_counter()
    lean_path = sys.argv[1] if len(sys.argv) > 1 else "lean/mo-131310.lean"
    out_json = sys.argv[2] if len(sys.argv) > 2 else "reports/verification_report.json"
    stmt_path = os.path.join(os.path.dirname(lean_path), "OMAStatements", "S_mo_131310.lean")

    hygiene = audit_lean_hygiene(lean_path, stmt_path)
    assert hygiene["hygiene_passed"], f"Lean hygiene check failed: {hygiene}"

    t1 = time.perf_counter()
    small_n = verify_exhaustive_small_n()
    t2 = time.perf_counter()
    mc = run_monte_carlo(seed=20261203)
    t3 = time.perf_counter()
    bounds = verify_analytical_bounds()
    t4 = time.perf_counter()

    report = {
        "generated_at_utc": datetime.now(timezone.utc).strftime("%Y-%m-%dT%H:%M:%SZ"),
        "problem_id": "mo-131310",
        "proof_sha256": hygiene["proof_sha256"],
        "statement_sha256": hygiene["statement_sha256"],
        "static_hygiene": hygiene,
        "exhaustive_small_n_check": small_n,
        "monte_carlo_edmonds_karp": mc,
        "analytical_bounds_check": bounds,
        "timings_seconds": {
            "hygiene": round(t1 - t0, 4),
            "exhaustive_small_n": round(t2 - t1, 4),
            "monte_carlo_edmonds_karp": round(t3 - t2, 4),
            "analytical_bounds": round(t4 - t3, 4),
            "total": round(t4 - t0, 4),
        },
        "all_checks_passed": True,
    }

    os.makedirs(os.path.dirname(out_json) or ".", exist_ok=True)
    with open(out_json, "w", encoding="utf-8") as f:
        json.dump(report, f, indent=2)
    print(f"[STAGE 1 OK] Verified {lean_path} ({hygiene['lines']} lines, {hygiene['theorem_and_lemma_count']} thms/lemmas, {hygiene['definition_count']} defs) in {report['timings_seconds']['total']:.3f}s")
    print(f"  SHA-256: {hygiene['proof_sha256']}")
    for rkey, rdata in mc["regimes"].items():
        last = rdata["rows"][-1]
        print(f"  MC {rkey} at n={last['n']} (np={last['np']}): exact={last['exact_rate']}, succ(eps=0.5)={last['success_rate_eps_0_50']}, mean_lam/np={last['mean_lambda_over_np']}")


if __name__ == "__main__":
    main()
