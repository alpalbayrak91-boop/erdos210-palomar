#!/usr/bin/env python3
"""Unit tests for Erdos 210 CP-SAT counterexample search and exact witness verifier."""
import math
import os
import sys
import unittest

sys.path.insert(0, os.path.abspath(os.path.join(os.path.dirname(__file__), "..", "scripts")))
from erdos210_cpsat_search import (
    OEIS_A003034,
    exact_ordinary_lines,
    solve_grid_cpsat,
    solve_melchior_profile_cpsat,
)
from erdos210_extended_search import build_sharp_integer_witnesses


class TestErdos210WitnessesAndCPSAT(unittest.TestCase):
    def test_sharp_integer_witnesses_match_a003034(self):
        witnesses = build_sharp_integer_witnesses()
        self.assertEqual(sorted(witnesses.keys()), [3, 4, 5, 6, 7, 8, 9, 12])
        for n, data in witnesses.items():
            ver = exact_ordinary_lines(data["points"])
            self.assertEqual(ver["n"], n)
            self.assertFalse(ver["is_collinear"])
            self.assertEqual(ver["t2"], OEIS_A003034[n])
            self.assertGreaterEqual(7 * ver["t2"], 3 * n)
            if n >= 8:
                self.assertGreaterEqual(13 * ver["t2"], 6 * n)

    def test_melchior_barrier_at_n9(self):
        r9 = solve_melchior_profile_cpsat(9)
        self.assertEqual(r9["status"], "OPTIMAL")
        self.assertEqual(r9["melchior_min_t2"], 3)
        self.assertTrue(r9["melchior_alone_below_km"])

    def test_cpsat_5x5_km_infeasible_small_n(self):
        for n in [3, 4, 5, 6, 7]:
            km_lb = math.ceil(3 * n / 7)
            r = solve_grid_cpsat(n, 5, 5, upper_target=km_lb - 1, time_limit_s=5.0)
            self.assertEqual(r["status"], "INFEASIBLE")


if __name__ == "__main__":
    unittest.main()
