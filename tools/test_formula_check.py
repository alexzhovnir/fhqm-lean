"""Run:  python -m unittest tools.test_formula_check"""
import unittest

from tools.formula_check import main

MASSES = "0.51099895,105.6583755,1776.93,2.16,4.70,93.5,1273,4183,172570,80369.2,91188,125200"


class TestFormulaCheck(unittest.TestCase):
    def test_dense_lattice_is_not_evidence(self):
        r = main(["--bases", "phi,pi:2", "--max-exp", "115", "--unit", "last", "--values", MASSES])
        self.assertGreater(r["p"], 0.05)
        self.assertLess(r["bits_gained"], r["bits_spent"])

    def test_true_sparse_formula_is_detected(self):
        r = main(["--bases", "2", "--max-exp", "12", "--unit", "1", "--values", "2,8,64,1024,4096"])
        self.assertLessEqual(r["p"], 0.01)
        self.assertGreater(r["bits_gained"], r["bits_spent"])

    def test_noisy_sparse_formula_is_still_detected(self):
        r = main(["--bases", "2", "--max-exp", "12", "--unit", "1", "--values", "2.001,7.996,64.02,1023.7,4097"])
        self.assertLessEqual(r["p"], 0.01)

    def test_random_numbers_on_sparse_lattice_fail(self):
        r = main(["--bases", "2", "--max-exp", "12", "--unit", "1", "--values", "3.1,11.7,90.2,1500,2900"])
        self.assertGreater(r["p"], 0.05)


if __name__ == "__main__":
    unittest.main()
