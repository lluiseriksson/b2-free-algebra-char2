"""Pytest suite for exact verification of BEJKL (2012) Conjecture b2charp at p = 2."""

from pathlib import Path
import sys

ROOT = Path(__file__).resolve().parent.parent
sys.path.insert(0, str(ROOT / "scripts"))

import verify_zero_float as vzf  # noqa: E402
import hp_check as hpc  # noqa: E402


def test_ast_zero_float() -> None:
    tup = vzf.ast_zero_float_check(ROOT / "scripts" / "verify_zero_float.py")
    assert tup == (0, 0, 0, 0, 0)


def test_complete_graph_vanishing() -> None:
    for n in (3, 5, 7, 9):
        all_m = (1 << n) - 1
        jn = [all_m ^ (1 << i) for i in range(n)]
        assert all(vzf.p_i(jn, i, n) == 0 for i in range(n))


def test_f_n_on_tn() -> None:
    for n in (3, 5, 7):
        k = (n - 1) // 2
        rest = tuple(range(n))
        tval = 0
        for bits in range(1 << k):
            br = []
            for t in range(k):
                a1, b1 = 2 * t + 1, 2 * t + 2
                br.extend((b1, a1) if (bits >> t) & 1 else (a1, b1))
            tval ^= vzf.p_i(vzf.q_matrix((0,) + tuple(br) + rest, n), 0, n)
        assert tval == 1


def test_exhaustive_l3_and_dims() -> None:
    r1 = vzf.dim_b2_f2((2, 2, 2))
    assert r1["dim_b2"] == 3 and r1["ts_indep_delta"] == 1
    r2 = vzf.dim_b2_f2((3, 2, 2))
    assert r2["dim_b2"] == 2
    r3 = vzf.dim_b2_f2((4, 2, 2))
    assert r3["dim_b2"] == 3 and r3["ts_indep_delta"] == 1
    r4 = vzf.dim_b2_f2((2, 2, 2, 2))
    assert r4["dim_b2"] == 7 and r4["ts_indep_delta"] == 4


def test_pi_rot_invariance_and_square() -> None:
    w = (0, 1, 2, 0, 2, 1)
    assert vzf.q_matrix(w, 3) == vzf.q_matrix(w[1:] + w[:1], 3)
    sq = (0, 2, 1, 0, 2, 1)
    assert vzf.q_matrix(sq, 3) == [6, 5, 3]


def test_hp_check() -> None:
    res = hpc.run_hp_check()
    assert res["status"] == "PASS"
    assert res["max_err"] == "0.0"
