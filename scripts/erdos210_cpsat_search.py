#!/usr/bin/env python3
"""
Erdos Problem 210 (Ordinary Lines) — Exact CP-SAT Counterexample Search (n <= 12)
and Independent Exact-Arithmetic Witness Verifier.
"""
import json
import math
import time
from collections import defaultdict
from ortools.sat.python import cp_model

OEIS_A003034 = {
    3: 3, 4: 3, 5: 4, 6: 3, 7: 3, 8: 4, 9: 6, 10: 5, 11: 6, 12: 6,
}


def exact_ordinary_lines(points):
    pts = list(points)
    n = len(pts)
    assert len(set(pts)) == n, "Duplicate points!"
    line_to_pts = defaultdict(set)
    for i in range(n):
        x1, y1 = pts[i]
        for j in range(i + 1, n):
            x2, y2 = pts[j]
            a = y1 - y2
            b = x2 - x1
            c = x1 * y2 - x2 * y1
            g = math.gcd(math.gcd(abs(a), abs(b)), abs(c))
            a, b, c = a // g, b // g, c // g
            if a < 0 or (a == 0 and b < 0):
                a, b, c = -a, -b, -c
            line_to_pts[(a, b, c)].add(i)
            line_to_pts[(a, b, c)].add(j)

    max_collinear = max(len(s) for s in line_to_pts.values()) if line_to_pts else 0
    is_collinear = (max_collinear == n)
    ord_lines = [sorted(s) for s in line_to_pts.values() if len(s) == 2]
    size_hist = defaultdict(int)
    for s in line_to_pts.values():
        size_hist[len(s)] += 1
    return {
        "n": n,
        "is_collinear": is_collinear,
        "t2": len(ord_lines),
        "ordinary_pairs": sorted(ord_lines),
        "line_size_histogram": dict(sorted(size_hist.items())),
    }


def build_grid_lines(W, H):
    pts = [(x, y) for x in range(W) for y in range(H)]
    N = len(pts)
    line_to_pts = defaultdict(set)
    for i in range(N):
        x1, y1 = pts[i]
        for j in range(i + 1, N):
            x2, y2 = pts[j]
            a = y1 - y2
            b = x2 - x1
            c = x1 * y2 - x2 * y1
            g = math.gcd(math.gcd(abs(a), abs(b)), abs(c))
            a, b, c = a // g, b // g, c // g
            if a < 0 or (a == 0 and b < 0):
                a, b, c = -a, -b, -c
            line_to_pts[(a, b, c)].add(i)
            line_to_pts[(a, b, c)].add(j)
    lines = [sorted(s) for s in line_to_pts.values()]
    return pts, lines


def solve_grid_cpsat(n, W, H, upper_target=None, time_limit_s=15.0):
    t0 = time.time()
    pts, lines = build_grid_lines(W, H)
    N = len(pts)
    model = cp_model.CpModel()

    x = [model.NewBoolVar(f"x_{i}") for i in range(N)]
    model.Add(sum(x) == n)

    ord_vars = []
    for li, line_pts in enumerate(lines):
        L = len(line_pts)
        if L >= n:
            model.Add(sum(x[i] for i in line_pts) <= n - 1)
        s = model.NewIntVar(0, min(L, n), f"s_{li}")
        model.Add(s == sum(x[i] for i in line_pts))
        is2 = model.NewBoolVar(f"ord_{li}")
        ge2 = model.NewBoolVar(f"ge2_{li}")
        le2 = model.NewBoolVar(f"le2_{li}")
        model.Add(s >= 2).OnlyEnforceIf(ge2)
        model.Add(s <= 1).OnlyEnforceIf(ge2.Not())
        model.Add(s <= 2).OnlyEnforceIf(le2)
        model.Add(s >= 3).OnlyEnforceIf(le2.Not())
        model.AddBoolAnd([ge2, le2]).OnlyEnforceIf(is2)
        model.AddBoolOr([ge2.Not(), le2.Not()]).OnlyEnforceIf(is2.Not())
        ord_vars.append(is2)

    t2_var = model.NewIntVar(0, n * (n - 1) // 2, "t2")
    model.Add(t2_var == sum(ord_vars))
    if upper_target is not None:
        model.Add(t2_var <= upper_target)
    else:
        model.Minimize(t2_var)

    solver = cp_model.CpSolver()
    solver.parameters.max_time_in_seconds = time_limit_s
    solver.parameters.num_search_workers = 4
    status = solver.Solve(model)
    elapsed = round(time.time() - t0, 3)

    res = {
        "n": n,
        "grid": f"{W}x{H}",
        "mode": f"counterexample(t2<={upper_target})" if upper_target is not None else "minimize_t2",
        "status": solver.StatusName(status),
        "elapsed_s": elapsed,
    }
    if status in (cp_model.OPTIMAL, cp_model.FEASIBLE):
        chosen = [pts[i] for i in range(N) if solver.Value(x[i]) == 1]
        ver = exact_ordinary_lines(chosen)
        assert ver["t2"] == solver.Value(t2_var)
        assert not ver["is_collinear"]
        res["t2"] = ver["t2"]
        res["points"] = chosen
        res["line_size_histogram"] = ver["line_size_histogram"]
    else:
        res["t2"] = None
    return res


def solve_melchior_profile_cpsat(n):
    model = cp_model.CpModel()
    pairs = n * (n - 1) // 2
    t = {}
    for k in range(2, n):
        max_tk = pairs // (k * (k - 1) // 2)
        t[k] = model.NewIntVar(0, max_tk, f"t_{k}")
    model.Add(sum(t[k] * (k * (k - 1) // 2) for k in range(2, n)) == pairs)
    model.Add(t[2] >= 3 + sum((k - 3) * t[k] for k in range(4, n)))
    model.Minimize(t[2])
    solver = cp_model.CpSolver()
    status = solver.Solve(model)
    min_t2 = solver.Value(t[2]) if status == cp_model.OPTIMAL else None
    profile = {k: solver.Value(t[k]) for k in range(2, n) if solver.Value(t[k]) > 0} if status == cp_model.OPTIMAL else {}
    km_lb = math.ceil(3 * n / 7)
    cs_lb = math.ceil(6 * n / 13) if n >= 8 else None
    return {
        "n": n,
        "status": solver.StatusName(status),
        "melchior_min_t2": min_t2,
        "melchior_profile": profile,
        "km_lower_bound": km_lb,
        "cs_lower_bound": cs_lb,
        "oeis_a003034": OEIS_A003034[n],
        "melchior_alone_below_km": (min_t2 < km_lb) if min_t2 is not None else False,
    }
