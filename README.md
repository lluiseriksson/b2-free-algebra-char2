# Unconditional Resolution of the Characteristic-2 Dimension Conjecture for $B_2(A_n(\mathbb{F}_p))$

Author: Lluis Eriksson (MIT License)

This repository accompanies the paper *Unconditional Resolution of the Characteristic-2 Dimension Conjecture for $B_2(A_n(\mathbb{F}_p))$* (`paper/main.tex`, `paper/main.pdf`), which gives a complete, unconditional analytical resolution of Conjecture 4.7 (arXiv:1203.1893, label `b2charp`) of Bhupatiraju, Etingof, Jordan, Kuszmaul, and Li (*J. Algebra* 372 (2012), 251 to 274):

$$\dim_{\mathbb{F}_p} B_2(A_n(\mathbb{F}_p))[m] = \begin{cases} 2^{n-2} & \text{if } \exists i \in [n],\; p \nmid m_i, \\ 2^{n-1} - 1 & \text{if } \forall i \in [n],\; p \mid m_i, \end{cases}$$

for all $n \ge 2$, all primes $p$, and all positive multidegrees $m = (m_1, \dots, m_n) \in \mathbb{Z}_{>0}^n$.

## Repository Layout

- `paper/main.tex`, `paper/main.pdf`: Full paper (Sections 2 to 4 are purely analytical; Appendix A documents the verification scope).
- `lean/B2Char2.lean`, `lean/AuditAxioms.lean`: Pure-`Init` Lean 4.36.0 formalization (no Mathlib, `warningAsError = true`, zero `sorry`, zero `native_decide`) auditing 28 declarations with axioms within `{propext, Classical.choice, Quot.sound}`.
- `scripts/verify_zero_float.py`: Exact zero-float $\mathbb{F}_2$ verification script (self-AST audit `(0, 0, 0, 0, 0)`).
- `scripts/hp_check.py`: 50-digit `mpmath` numerical cross-check of the integer binomial identities (not a proof of exactness).
- `scripts/check_tex_parity.py`: Automated parity checker between `paper/main.tex`, `results/verify_summary.json`, `results/hp_check.json`, and `results/axiom_audit.log`.
- `tests/test_b2.py`: `pytest -W error` test suite (`6/6` tests).
- `results/`: Saved outputs (`verify_summary.json`, `hp_check.json`, `axiom_audit.log`).
- `SHA256SUMS`: LF SHA-256 checksums for all tracked deliverables.

## Note on Indexing Convention

The paper indexes generators as $x_1, \dots, x_n$ (`[n] = {1, ..., n}`), while the companion Lean and Python code index generators as `0, ..., n - 1`.

## Honest Verification Scope

The proof of the main theorem in Sections 2 to 4 is purely analytical (relying only on cited theorems of BEJKL 2012 and Feigin and Shoikhet 2007). The Lean module formalizes the combinatorial xor-fold identities, subset parity, mod-2 Pfaffian expansion and rank-at-most-2 update cancellation, matrix `Q(w)` properties, oddness of `m - 1`, dimension split identity, and kernel checks at `n = 3, 5`; it does not formalize the free associative algebra, the quotient $B_2(A_n(\mathbb{F}_2))$, the specialization/shift homomorphisms, the general-$k$ evaluation of $F_n(T_{[n]}(2, \dots, 2))$, or the cited literature theorems.

## Reproduction

```bash
python3 scripts/verify_zero_float.py
python3 scripts/hp_check.py
pytest -W error -v
python3 scripts/check_tex_parity.py
cd lean && lake build && lake env lean AuditAxioms.lean && lake env leanchecker --fresh B2Char2
```
