# Lean 4 Formalization (`SunDeterminants`)

This directory contains a **zero-`sorry`, zero-global-axiom** Lean 4 + Mathlib (`v4.36.0`) formalization of the linear-algebraic and algebraic core of our unified proof of eight determinant conjectures of Z.-W. Sun ([arXiv:2405.03626](https://arxiv.org/abs/2405.03626)).

## What Is Formally Proved

All classical analytic inputs (Chapman's 2004 formulas for $\det C_p(x), \det C_p^*(x)$, Dirichlet's class number formula for $f_Q(1)$, and the cyclotomic residue sums $R_{-3}, \dots, R_1$) are passed as **explicit theorem hypotheses** rather than global axioms, so `#print axioms` on every theorem reports only Lean's standard foundational axioms (`propext`, `Classical.choice`, `Quot.sound`).

| File | Key Theorems | Status |
|---|---|---|
| `SunDeterminants/Bordering.lean` | `rank2_bordering_lemma` (Lemma 2.1 over any `CommRing`), `gram_minor_formula` (Lemma 2.2 over any `Field`) | Unconditional, zero `sorry` |
| `SunDeterminants/Conjecture41.lean` | `sunMat_minusOne_det_reduction`, `conjecture_4_1_i_mod1/3`, `conjecture_4_1_ii_mod1/3` (real `Matrix.det` with `legendreSym`) | Zero `sorry` (given Chapman 2004) |
| `SunDeterminants/ResidueEngine.lean` | `np_dvd_eight`, `np_strictly_pos`, `np_is_pos_int` ($n_p \in \mathbb{Z}_{>0}$, **unconditional**); algebraic & Gram-matrix `Matrix.det` proofs of **Conjectures 3.5(i), 3.6(i), 4.2, 4.3, 4.4 (+ new $p\equiv 1$ companion), 4.5, 4.6 (+ closed-form $n_p$)** | Zero `sorry` |

## Build Locally

```bash
cd lean
lake exe cache get
lake build
```
