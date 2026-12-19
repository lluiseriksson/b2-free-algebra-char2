"""50-dps mpmath high-precision numerical cross-check for exact integer identities.

NOTE: This script is a high-precision numerical cross-check only; exact proofs
are purely algebraic in the paper and verified over Z/F_2 in verify_zero_float.py
and Lean 4.36.0.
"""

from __future__ import annotations

import json
from pathlib import Path
import mpmath as mp

mp.mp.dps = 50


def run_hp_check() -> dict[str, object]:
    # Cross-check exact sums sum_{s=0}^k C(2k, 2s) = 2^{2k-1} and sum_{k>=1} C(n, 2k+1) = 2^{n-1} - n
    rows = []
    max_err = mp.mpf("0")
    for n in range(2, 21):
        lhs = mp.fsum([mp.binomial(n, 2 * k + 1) for k in range(1, (n - 1) // 2 + 1)])
        rhs = mp.power(2, n - 1) - n
        err = abs(lhs - rhs)
        if err > max_err:
            max_err = err
        assert err == 0
        # Also check even-subset count for n = 2k+1
        if n % 2 == 1:
            k = (n - 1) // 2
            elhs = mp.fsum([mp.binomial(2 * k, 2 * s) for s in range(k + 1)])
            erhs = mp.power(2, 2 * k - 1)
            eerr = abs(elhs - erhs)
            if eerr > max_err:
                max_err = eerr
            assert eerr == 0
        rows.append({
            "n": n,
            "dim_non_even": int(mp.power(2, n - 2)),
            "dim_all_even": int(mp.power(2, n - 1) - 1),
            "omega_odd_ge3": int(rhs),
        })
    res = {"dps": 50, "max_err": mp.nstr(max_err, 5), "n_range": [2, 20], "rows": rows, "status": "PASS"}
    out_path = Path(__file__).resolve().parent.parent / "results" / "hp_check.json"
    out_path.parent.mkdir(parents=True, exist_ok=True)
    out_path.write_text(json.dumps(res, indent=2) + "\n", encoding="utf-8")
    print("HP_CHECK_PASS", res["max_err"])
    return res


if __name__ == "__main__":
    run_hp_check()
