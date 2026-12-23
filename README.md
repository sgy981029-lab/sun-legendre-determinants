# A Unified Proof of Eight Determinant Conjectures of Z.-W. Sun

> **在线阅读（GitHub Pages）：** https://sgy981029-lab.github.io/sun-legendre-determinants/
> · [LaTeX 论文源码](paper/sun_legendre_determinants.tex)
> · [Lean 4 形式化证明](lean/)
> · [精确符号验证脚本](scripts/verify_symbolic.py)
> · [精确数值验证脚本](scripts/verify_numerical.py)

A self-contained proof of **eight open conjectures** from Z.-W. Sun's preprint *Problems and results on determinants involving Legendre symbols* ([arXiv:2405.03626](https://arxiv.org/abs/2405.03626)), together with **two new extensions**, backed by a **zero-`sorry` Lean 4 + Mathlib4 formalization** and exact symbolic/numerical Python 3 verification scripts (standard library only).

## Summary of Results

For an odd prime $p > 3$, let $n = (p-1)/2$, $\chi(\cdot) = \left(\frac{\cdot}{p}\right)$, $\chi_2 = \left(\frac{2}{p}\right)$, and
$$\Delta_I^{(\delta)}(x, y, z, w) := \det\left[x + \left(\frac{j+k+\delta}{p}\right) + \left(\frac{j}{p}\right)y + \left(\frac{k}{p}\right)z + \left(\frac{jk}{p}\right)w\right]_{j,k \in I}.$$

| Conjecture in arXiv:2405.03626 | Shift $\delta$ | Index set $I$ | Status in this repo |
|---|---|---|---|
| **Conjecture 3.5(i)** | $0$ | $\{1, \dots, n\}$ | **Proved** (both $p \equiv 1, 3 \pmod 4$) |
| **Conjecture 3.6(i)** | $0$ | $\{1, \dots, n-1\}$ | **Proved** (both $p \equiv 1, 3 \pmod 4$) |
| **Conjecture 4.1(i) & (ii)** | $-1$ | $\{1, \dots, n\}$ and $\{1, \dots, n+1\}$ | **Proved** (both $p \equiv 1, 3 \pmod 4$) |
| **Conjecture 4.2** | $-1$ | $\{1, \dots, n-1\}$ | **Proved** (both $p \equiv 1, 3 \pmod 4$) |
| **Conjecture 4.3** | $-1$ | $\{0, \dots, n\}$ | **Proved** (both $p \equiv 1, 3 \pmod 4$) |
| **Conjecture 4.4** | $-1$ | $\{0, \dots, n-1\}$ | **Proved** ($p \equiv 3 \pmod 4$) + **New companion theorem** for $p \equiv 1 \pmod 4$ |
| **Conjecture 4.5** | $+1$ | $\{0, \dots, n\}$ | **Proved** (both $p \equiv 1, 3 \pmod 4$) |
| **Conjecture 4.6** | $+1$ | $\{1, \dots, n\}$ | **Proved** (both $p \equiv 1, 3 \pmod 4$) + **Closed form of $n_p$ & full 4-variable $(x,y,z,w)$ extension** |

### Highlight: Closed Form of Sun's Integer $n_p$ (Conjecture 4.6)

For every prime $p \equiv 1 \pmod 4$ (where $\varepsilon_p^{h(p)} = a_p + b_p\sqrt{p}$), Sun conjectured the existence of a positive integer $n_p$ in Conjecture 4.6 (with computed values $n_5=1, n_{13}=11, n_{17}=39, n_{29}=68, n_{37}=230, n_{41}=1441, n_{53}=256$). We prove the full four-variable identity and determine $n_p$ explicitly:

$$n_p = \frac{p(p-1)}{4}\,b_p - \frac{p-3}{2}\,a_p - 1 \in \mathbb{Z}_{>0}.$$

---

## Proof Method (Unified Architecture)

All eight conjectures follow from two elementary ingredients:

1. **Rank-Two Bordering Lemma (6 lines, ring-theoretic):**
   For $\delta = -1$ and any index set $I$ containing $1$, column $1$ and row $1$ of $A = [\chi(j+k-1)]_{j,k\in I}$ equal $\mathbf{v} = (\chi(j))_{j\in I}$. Three elementary row/column operations on the bordered $(|I|+2)\times(|I|+2)$ matrix reduce the entire 4-variable determinant $(x, y, z, w)$ to the 1-variable determinant $\det(A + x\mathbf{1}\mathbf{1}^\top) = c_0 + c_1 x$:
   $$\det(A + U P U^\top) = c_0\big((1+y)(1+z) + w(1-x)\big) + c_1\big((w+1)x - yz\big).$$
   Combined with Chapman's (2004) formula for $C_p(x)$ and $C_p^*(x)$, this proves **Conjecture 4.1** immediately.

2. **Cyclotomic Vandermonde Factorization + Residue Theorem on $\mathbb{P}^1(\mathbb{C})$:**
   Writing $\chi(m) = \frac{1}{G} + \frac{2}{G}\sum_{r\in Q}\zeta^{rm} - \frac{p}{G}\mathbf{1}_{p\mid m}$ expresses $A^*(x) = M(x) - \frac{p}{G}e_n e_n^\top$, $A_0 = M_0 - \frac{p}{G}e_0 e_0^\top$, and $A_{4.3}(x) = N(x) - \frac{p}{G}(e_0 e_1^\top + e_1 e_0^\top)$ as low-rank perturbations of Vandermonde factorizations $V D^{(\sigma)}(x) V^\top$ on nodes $\{1\} \cup \{\zeta^r : r \in Q\}$.
   Using $g'(x_\alpha) f_N(x_\alpha) = p x_\alpha^{-1}$, every inverse entry reduces to exact residue sums $R_k = \sum_\alpha x_\alpha^k / g'(x_\alpha)^2$ ($k \in \{-3,-2,-1,0,1\}$) evaluated via the Laurent/Taylor expansions of $f_N(X)/g(X)$ at $\infty$ and $0$, together with Dirichlet's class number formula for $f_Q(1)$. This resolves **Conjectures 3.5(i), 3.6(i), 4.2, 4.3, 4.4, 4.5, and 4.6** uniformly.

---

## Lean 4 + Mathlib4 Formalization (`lean/`)

The [`lean/`](lean/) directory contains a complete, **zero-`sorry`, zero-global-axiom** Lean 4 (`v4.36.0` + Mathlib4) formalization (`lake build SunDeterminants`):

- **[`lean/SunDeterminants/Bordering.lean`](lean/SunDeterminants/Bordering.lean)** *(unconditional)*: Proves the **Rank-Two Bordering Lemma** (`rank2_bordering_lemma`, Lemma 2.1) over an arbitrary commutative ring `R` and the **Gram Minor / Matrix Determinant Lemma** (`gram_minor_formula`, Lemma 2.2) over an arbitrary field `K`.
- **[`lean/SunDeterminants/Conjecture41.lean`](lean/SunDeterminants/Conjecture41.lean)**: Defines the real Legendre-symbol matrices using Mathlib's `legendreSym`, proves the matrix-level determinant reduction (`sunMat_minusOne_det_reduction`), and proves all four cases of **Conjecture 4.1(i)–(ii)** (`conjecture_4_1_i_mod1`, `conjecture_4_1_i_mod3`, `conjecture_4_1_ii_mod1`, `conjecture_4_1_ii_mod3`) parameterized explicitly by Chapman's (2004) evaluations.
- **[`lean/SunDeterminants/ResidueEngine.lean`](lean/SunDeterminants/ResidueEngine.lean)**:
  - *(unconditional)* Proves `np_is_pos_int`: $n_p = \frac{p(p-1)}{4}b_p - \frac{p-3}{2}a_p - 1 \in \mathbb{Z}_{>0}$ for every prime $p \ge 5$, $p \equiv 1 \pmod 4$.
  - Formalizes all determinant and Gram-matrix proofs for **Conjectures 3.5(i), 3.6(i), 4.2, 4.3, 4.4 (+ $p \equiv 1 \pmod 4$ companion), 4.5, and 4.6 (+ full 4-variable $p \equiv 1 \pmod 4$ extension)**, taking classical analytic inputs (Chapman 2004, Dirichlet's class number formula for $f_Q(1)$, and cyclotomic residue sums $R_k$) as explicit theorem hypotheses rather than global axioms.

See [`lean/README.md`](lean/README.md) for the complete theorem-to-paper map.

---

## Repository Layout

```text
.
├── paper/
│   └── sun_legendre_determinants.tex   # Full LaTeX manuscript (amsart)
├── lean/
│   ├── lakefile.toml                   # Lean 4 + Mathlib4 v4.36.0 project
│   ├── lean-toolchain                  # leanprover/lean4:v4.36.0
│   ├── README.md                       # Formalization scope & theorem map
│   ├── SunDeterminants.lean            # Root module
│   └── SunDeterminants/
│       ├── Bordering.lean              # Lemma 2.1 & Lemma 2.2 (unconditional)
│       ├── Conjecture41.lean           # Conjecture 4.1(i)–(ii) via Mathlib legendreSym
│       └── ResidueEngine.lean          # Conjectures 3.5(i), 3.6(i), 4.2–4.6 & unconditional n_p ∈ Z_{>0}
├── docs/
│   └── index.html                      # Readable self-contained HTML page (GitHub Pages)
├── scripts/
│   ├── verify_symbolic.py              # Exact symbolic prover over Q[p,G,chi2,ap,bp,eta,x,y,z,w]
│   └── verify_numerical.py             # Independent exact Bareiss determinant check (5 <= p <= 53)
├── .github/workflows/verify.yml        # Automated CI verification (Python + Lean 4)
├── LICENSE
└── README.md
```

## Reproduce Verification

### 1. Lean 4 Formal Verification (`leanprover/lean4:v4.36.0`)

```bash
cd lean
lake exe cache get
lake build SunDeterminants
```

### 2. Python Exact Symbolic & Numerical Verification

Requires Python 3.8+ (standard library only, no third-party dependencies):

```bash
python3 scripts/verify_symbolic.py
python3 scripts/verify_numerical.py
```

Both scripts end with `ALL CHECKS PASSED`.

## Build the PDF

```bash
cd paper && pdflatex sun_legendre_determinants.tex && pdflatex sun_legendre_determinants.tex
```

---

## 中文简介

本仓库给出孙智伟 2024 年论文 *Problems and results on determinants involving Legendre symbols*（`arXiv:2405.03626`）中 **8 条开放行列式猜想** 的统一初等证明，包括：

- **完全证明**：猜想 **3.5(i)、3.6(i)、4.1(i)–(ii)、4.2、4.3、4.4、4.5、4.6**（对所有素数 $p>3$，$p\equiv 1,3\pmod 4$ 全部情形）。
- **两项新增推广**：
  1. 补全了猜想 **4.4** 在 $p\equiv 1\pmod 4$ 下的显式公式；
  2. 将猜想 **4.6**（$p\equiv 1\pmod 4$）推广至完整四变量 $(x,y,z,w)$，并首次给出孙智伟所猜想的正整数 $n_p$ 的显式闭式 $n_p = \frac{p(p-1)}{4}b_p - \frac{p-3}{2}a_p - 1$ 及其整数性与正性证明。

所有核心矩阵引理、$n_p \in \mathbb{Z}_{>0}$ 的整性与正性证明、以及全部 8 条猜想与 2 项推广的代数/Gram 行列式推导均已在 **`lean/` 目录中通过 Lean 4 + Mathlib4（`v4.36.0`）零 `sorry`、零全局公理形式化验证**；同时配有 `scripts/verify_symbolic.py`（纯标准库精确多元多项式引擎）与 `scripts/verify_numerical.py`（$5\le p\le 53$ 精确有理数行列式核验）。在线可读网页见 `docs/index.html`。
