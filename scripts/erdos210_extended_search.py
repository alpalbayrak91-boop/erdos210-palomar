#!/usr/bin/env python3
"""
Sharp integer-coordinate witnesses for Erdos Problem 210 attaining OEIS A003034(n)
for rational-realizable n in {3, 4, 5, 6, 7, 8, 9, 12}, plus 7x7 CP-SAT search.
"""
import math
from fractions import Fraction
from erdos210_cpsat_search import exact_ordinary_lines, solve_grid_cpsat, OEIS_A003034


def projective_transform_to_int(homog_pts, a, b, c):
    rats = []
    for X, Y, Z in homog_pts:
        denom = a * X + b * Y + c * Z
        assert denom != 0
        rats.append((Fraction(X, denom), Fraction(Y, denom)))
    lcm_d = 1
    for rx, ry in rats:
        lcm_d = math.lcm(lcm_d, rx.denominator, ry.denominator)
    return [(int(rx * lcm_d), int(ry * lcm_d)) for rx, ry in rats]


def build_sharp_integer_witnesses():
    witnesses = {
        3: [(0, 0), (1, 0), (0, 1)],
        4: [(0, 0), (1, 0), (2, 0), (0, 1)],
        5: [(0, 0), (1, 0), (2, 0), (3, 0), (0, 1)],
        6: [(0, 0), (0, 3), (0, 2), (3, 0), (4, 0), (2, 1)],
        7: [(0, 0), (0, 15), (0, 10), (15, 0), (20, 0), (10, 5), (12, 6)],
        8: projective_transform_to_int(
            [(0, 0, 1), (1, 0, 1), (1, 1, 1), (0, 1, 1),
             (1, 0, 0), (0, 1, 0), (1, 1, 0), (1, -1, 0)], 2, 3, 5),
        9: [(2, 0), (2, 2), (2, 4), (3, 1), (3, 2), (3, 3), (4, 0), (4, 2), (4, 4)],
        12: projective_transform_to_int(
            [(1, 0, 1), (0, 1, 1), (-1, 1, 1), (-1, 0, 1), (0, -1, 1), (1, -1, 1),
             (1, 0, 0), (0, 1, 0), (1, -1, 0), (2, -1, 0), (1, 1, 0), (1, -2, 0)], 3, 5, 11),
    }
    verified = {}
    for n, pts in sorted(witnesses.items()):
        v = exact_ordinary_lines(pts)
        assert not v["is_collinear"]
        assert v["t2"] == OEIS_A003034[n]
        verified[n] = {
            "n": n,
            "t2": v["t2"],
            "oeis_a003034": OEIS_A003034[n],
            "points": pts,
            "line_size_histogram": v["line_size_histogram"],
        }
    return verified
