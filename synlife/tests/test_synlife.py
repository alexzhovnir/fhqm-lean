"""Tests with controls.  Run:  python -m unittest synlife.tests.test_synlife"""
import unittest

import numpy as np

from synlife import experiments as ex
from synlife.model import make_system, simulate


class TestSynLife(unittest.TestCase):
    def test_row_sums_are_contracting(self):
        for seed in range(10):
            s = make_system(seed)
            self.assertLessEqual(np.max(np.sum(np.abs(s.M), axis=1)), s.q + 1e-12)

    def test_no_runaway_without_clipping(self):
        self.assertLessEqual(ex.exp_boundedness(10), 1 + 1e-9)

    def test_state_keeps_moving(self):
        x = simulate(make_system(0), 3000)[1000:]
        self.assertTrue(np.all(np.std(np.abs(x), axis=0) > 1e-3))

    def test_contraction_bound(self):
        self.assertLessEqual(ex.exp_contraction(), 1 + 1e-9)

    def test_identity_separates_self_from_strangers(self):
        r = ex.exp_identity(10)
        self.assertLess(max(max(v) for k, v in r.items() if k != "unrelated system"),
                        min(r["unrelated system"]))

    def test_replication_separates_child_from_strangers(self):
        r = ex.exp_replication(10)
        for k in ("child, mutation 0", "child, mutation 0.01", "child, mutation 0.05"):
            self.assertLess(max(r[k]), min(r["unrelated system"]))


if __name__ == "__main__":
    unittest.main()
