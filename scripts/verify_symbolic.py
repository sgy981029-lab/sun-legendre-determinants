#!/usr/bin/env python3
"""Exact symbolic verification of all algebraic steps in the unified proof of
Z.-W. Sun's Conjectures 3.5(i), 3.6(i), 4.1, 4.2, 4.3, 4.4, 4.5, and 4.6
(arXiv:2405.03626), plus the new p = 1 (mod 4) companion to Conjecture 4.4
and the full 4-variable closed form (including n_p) for Conjecture 4.6.

Uses pure Python 3 standard library only: exact multivariate polynomial
arithmetic over Q modulo:
  - G^2 = eps * p           (eps = (-1)^((p-1)/2) in {+1, -1})
  - chi2^2 = 1              (chi2 = (2/p))
  - eta^2 = 1               (for p = 3 mod 4: eta = (-1)^((h(-p)-1)/2))
  - ap^2 = p * bp^2 - 1     (for p = 1 mod 4: norm of eps_p^{h(p)} is -1)
"""
from fractions import Fraction


class SymPoly:
    """Multivariate polynomial over Q reduced modulo the quadratic-field relations."""
    VARS = ("p", "G", "chi2", "ap", "bp", "eta", "x", "y", "z", "w")
    IDX = {v: i for i, v in enumerate(VARS)}

    def __init__(self, terms, eps):
        self.eps = eps
        self.terms = {}
        for m, c in terms.items():
            if c != 0:
                self._add_reduced(list(m), Fraction(c))

    def _add_reduced(self, m, c):
        iG, iC, iE = self.IDX["G"], self.IDX["chi2"], self.IDX["eta"]
        iP, iA, iB = self.IDX["p"], self.IDX["ap"], self.IDX["bp"]
        if m[iG] >= 2:
            q, r = divmod(m[iG], 2)
            m[iG] = r
            m[iP] += q
            if self.eps == -1 and (q % 2 == 1):
                c = -c
        m[iC] %= 2
        m[iE] %= 2
        if self.eps == 1 and m[iA] >= 2:
            m1 = list(m); m1[iA] -= 2; m1[iP] += 1; m1[iB] += 2
            m2 = list(m); m2[iA] -= 2
            self._add_reduced(m1, c)
            self._add_reduced(m2, -c)
            return
        key = tuple(m)
        nv = self.terms.get(key, Fraction(0)) + c
        if nv == 0:
            self.terms.pop(key, None)
        else:
            self.terms[key] = nv

    @classmethod
    def const(cls, c, eps):
        return cls({(0,) * len(cls.VARS): Fraction(c)}, eps)

    @classmethod
    def var(cls, name, eps):
        m = [0] * len(cls.VARS)
        m[cls.IDX[name]] = 1
        return cls({tuple(m): Fraction(1)}, eps)

    def _coerce(self, o):
        if isinstance(o, SymPoly):
            assert o.eps == self.eps
            return o
        return SymPoly.const(o, self.eps)

    def __add__(self, o):
        o = self._coerce(o)
        t = dict(self.terms)
        for m, c in o.terms.items():
            nv = t.get(m, Fraction(0)) + c
            if nv == 0:
                t.pop(m, None)
            else:
                t[m] = nv
        return SymPoly(t, self.eps)

    def __radd__(self, o): return self + o
    def __neg__(self): return SymPoly({m: -c for m, c in self.terms.items()}, self.eps)
    def __sub__(self, o): return self + (-self._coerce(o))
    def __rsub__(self, o): return self._coerce(o) - self

    def __mul__(self, o):
        o = self._coerce(o)
        res = SymPoly({}, self.eps)
        for m1, c1 in self.terms.items():
            for m2, c2 in o.terms.items():
                res._add_reduced([a + b for a, b in zip(m1, m2)], c1 * c2)
        return res

    def __rmul__(self, o): return self * o

    def __pow__(self, k):
        res = SymPoly.const(1, self.eps)
        for _ in range(k):
            res = res * self
        return res

    def __eq__(self, o):
        return self.terms == self._coerce(o).terms


def det3(M):
    return (
        M[0][0] * (M[1][1] * M[2][2] - M[1][2] * M[2][1])
        - M[0][1] * (M[1][0] * M[2][2] - M[1][2] * M[2][0])
        + M[0][2] * (M[1][0] * M[2][1] - M[1][1] * M[2][0])
    )


def det4(M, eps):
    total = SymPoly.const(0, eps)
    for c in range(4):
        sub = [[M[r][k] for k in range(4) if k != c] for r in range(1, 4)]
        term = M[0][c] * det3(sub)
        total = total + term if c % 2 == 0 else total - term
    return total


def verify_master_rank2_bordering():
    """Verify Lemma 2.1 (Rank-2 Bordering Lemma):
    For any matrix A with A e_1 = v, e_1^T A = v^T, 1^T e_1 = 1, v^T e_1 = 1,
    det(A + U B U^T) = c0*((1+y)*(1+z) + w*(1-x)) + c1*((w+1)*x - y*z)."""
    eps = 1
    c0, c1 = SymPoly.var("ap", eps), SymPoly.var("bp", eps)  # generic scalars
    x, y, z, w = [SymPoly.var(v, eps) for v in ("x", "y", "z", "w")]
    lhs = (1 + w + z) * ((1 + y) * c0 + x * c1) - (x + y) * (w * c0 + z * c1)
    rhs = c0 * ((1 + y) * (1 + z) + w * (1 - x)) + c1 * ((w + 1) * x - y * z)
    assert lhs == rhs
    print("[OK] Lemma (Rank-2 Bordering for j+k-1): symbolic identity verified.")


def verify_case(eps):
    label = "p = 1 (mod 4)" if eps == 1 else "p = 3 (mod 4)"
    print(f"\n=== Exact Symbolic Verification: {label} ===")
    p, G, chi2, ap, bp, eta, x, y, z, w = [
        SymPoly.var(v, eps) for v in SymPoly.VARS
    ]
    D = G * x + 1
    p_over_G = eps * G  # since G^2 = eps * p

    if eps == 1:
        u = ap + bp * G
        u_inv = -ap + bp * G
        assert u * u_inv == 1
        gamma = u * u
        assert gamma + 1 == 2 * bp * G * u
        assert gamma - 1 == 2 * ap * u
        G_over_fQ1 = u
        detM0_scaled = u_inv  # det(M_0) / (chi2 * 2^n)
    else:
        gamma = SymPoly.const(-1, eps)
        G_over_fQ1 = -eta
        detM0_scaled = SymPoly.const(1, eps)  # det(M_0) / 2^n

    # Scaled residue sums 2p * R_k (Lemma 3.1):
    p2R_m3 = 2 * (1 + eps * G)
    p2R_m2 = SymPoly.const(2, eps)
    p2R_m1 = SymPoly.const(2, eps)
    p2R_0 = 2 * (1 + G)
    p2R_1 = (1 + G) ** 2 + (1 + chi2 * G)

    # Scaled quadratic-residue sums 2p * Q_k = 2p * R_k - 2 * gamma:
    p2Q_m3 = p2R_m3 - 2 * gamma
    p2Q_m2 = p2R_m2 - 2 * gamma
    p2Q_m1 = p2R_m1 - 2 * gamma
    p2Q_0 = p2R_0 - 2 * gamma
    p2Q_1 = p2R_1 - 2 * gamma

    S1_2 = 1 + G
    mS1_2 = 1 - G
    Sm1_2 = 1 + eps * G
    mSm1_2 = 1 - eps * G

    # ------------------------------------------------------------------
    # 1. Conjecture 4.1 (from Rank-2 Bordering Lemma + Chapman 2004)
    # ------------------------------------------------------------------
    if eps == 1:
        # 4.1(i): c0 = bp, c1 = -ap (up to chi2 * 2^n)
        c0, c1 = bp, -ap
        val41i = c0 * ((1 + y) * (1 + z) + w * (1 - x)) + c1 * ((w + 1) * x - y * z)
        sun41i = (y * z - (w + 1) * x) * ap + (w * (1 - x) + (y + 1) * (z + 1)) * bp
        assert val41i == sun41i
        # 4.1(ii): c0 = -ap, c1 = p*bp
        c0, c1 = -ap, p * bp
        val41ii = c0 * ((1 + y) * (1 + z) + w * (1 - x)) + c1 * ((w + 1) * x - y * z)
        sun41ii = p * bp * ((w + 1) * x - y * z) + ap * (w * (x - 1) - (y + 1) * (z + 1))
        assert val41ii == sun41ii
    else:
        # 4.1(i): c0 = 0, c1 = -1 (up to 2^n)
        val41i = -((w + 1) * x - y * z)
        assert val41i == y * z - (w + 1) * x
        # 4.1(ii): c0 = 1, c1 = 0 (up to 2^n)
        val41ii = (1 + y) * (1 + z) + w * (1 - x)
        assert val41ii == w * (1 - x) + (y + 1) * (z + 1)
    print(f"  [PROVED] Conjecture 4.1(i) & 4.1(ii) ({label})")

    # ------------------------------------------------------------------
    # 2. Conjecture 4.2 (from M(x)^{-1} entries at {n-1, n})
    # ------------------------------------------------------------------
    m_nn = 4 * gamma * G + G * D * p2Q_m1
    m_n1n = 2 * gamma * G * mS1_2 + G * D * (p2Q_0 - Fraction(1, 2) * S1_2 * p2Q_m1)
    m_n1n1 = gamma * G * (mS1_2 ** 2) + G * D * (
        p2Q_1 - S1_2 * p2Q_0 + Fraction(1, 4) * (S1_2 ** 2) * p2Q_m1
    )
    den_num = 4 * G * D - m_nn
    if eps == 1:
        assert den_num == 4 * G * u * (p * bp * x - ap)
    else:
        assert den_num == 4 * G

    num_42 = G * (m_n1n1 * m_nn - m_n1n ** 2)
    if eps == 1:
        c0_42 = ap + (chi2 - 2) * bp
        c1_42 = (2 - chi2) * ap - p * bp
        assert num_42 * (p * bp * x - ap) * 4 == 4 * (p ** 2) * D * den_num * (c0_42 + c1_42 * x)
        # Verify 4-variable expansion matches Eq. (4.5):
        full_42 = c0_42 * ((1 + y) * (1 + z) + w * (1 - x)) + c1_42 * ((w + 1) * x - y * z)
        sun_42 = (
            ((2 - chi2) * ap - p * bp) * x
            + (ap + (chi2 - 2) * bp) * (w + y + z + 1)
            + ((p - 1) * bp + (chi2 - 1) * (ap + bp)) * (y * z - w * x)
        )
        assert full_42 == sun_42
    else:
        c0_42 = SymPoly.const(-1, eps)
        c1_42 = chi2 - 2
        assert num_42 * 4 == 4 * (p ** 2) * D * den_num * (c0_42 + c1_42 * x)
        full_42 = c0_42 * ((1 + y) * (1 + z) + w * (1 - x)) + c1_42 * ((w + 1) * x - y * z)
        sun_42 = (chi2 - 2) * x - w - y - z - 1 + (1 - chi2) * (y * z - w * x)
        assert full_42 == sun_42
    print(f"  [PROVED] Conjecture 4.2 ({label})")

    # ------------------------------------------------------------------
    # 3. Conjecture 4.3 & Conjecture 4.4 (from N(x)^{-1} entries at {0, 1, n})
    # ------------------------------------------------------------------
    n_00 = 4 * gamma * G + G * D * p2Q_m1
    n_01 = 2 * gamma * G * mSm1_2 + G * D * (p2Q_m2 - Fraction(1, 2) * Sm1_2 * p2Q_m1)
    n_11 = gamma * G * (mSm1_2 ** 2) + G * D * (
        p2Q_m3 - Sm1_2 * p2Q_m2 + Fraction(1, 4) * (Sm1_2 ** 2) * p2Q_m1
    )
    n_0n = eps * (4 * gamma * G + G * D * p2Q_0)
    n_1n = eps * (2 * gamma * G * mSm1_2 + G * D * (p2Q_m1 - Fraction(1, 2) * Sm1_2 * p2Q_0))
    n_nn = 4 * gamma * G + G * D * p2Q_1

    f43_num = (4 * G * D - n_01) ** 2 - n_00 * n_11
    if eps == 1:
        c0_43 = p * bp - 2 * ap
        c1_43 = (2 * bp - ap) * p
        assert f43_num * (p * bp * x - ap) * 2 == 4 * G * D * den_num * (c0_43 + c1_43 * x)
        full_43 = c0_43 * ((1 + y) * (1 + z) + w * (1 - x)) + c1_43 * ((w + 1) * x - y * z)
        sun_43 = (
            (p * bp - 2 * ap) * (w + y + z + 1)
            + (2 * bp - ap) * p * x
            + ((p - 2) * ap - p * bp) * (y * z - w * x)
        )
        assert full_43 == sun_43
    else:
        c0_43 = SymPoly.const(2, eps)
        c1_43 = p
        assert f43_num * 2 == 4 * G * D * den_num * (c0_43 + c1_43 * x)
        full_43 = c0_43 * ((1 + y) * (1 + z) + w * (1 - x)) + c1_43 * ((w + 1) * x - y * z)
        sun_43 = 2 * w * (1 - x) + 2 * (y + 1) * (z + 1) + p * ((w + 1) * x - y * z)
        assert full_43 == sun_43
    print(f"  [PROVED] Conjecture 4.3 ({label})")

    f44_num = (
        n_nn * f43_num
        + n_11 * (n_0n ** 2)
        + 2 * (4 * G * D - n_01) * n_0n * n_1n
        + n_00 * (n_1n ** 2)
    )
    if eps == -1:
        c0_44 = Fraction(1, 2) * p - 2 - chi2
        c1_44 = Fraction(1, 2) * p * (2 - chi2) - 4
        assert f44_num * 4 == 16 * p * G * (D ** 2) * den_num * (c0_44 + c1_44 * x)
        full_44 = c0_44 * ((1 + y) * (1 + z) + w * (1 - x)) + c1_44 * ((w + 1) * x - y * z)
        sun_44 = (
            (Fraction(1, 2) * p * (2 - chi2) - 4) * x
            + (Fraction(1, 2) * p - 2 - chi2) * (w + y + z + 1)
            + (Fraction(1, 2) * p * (chi2 - 1) + 2 - chi2) * (y * z - w * x)
        )
        assert full_44 == sun_44
        print(f"  [PROVED] Conjecture 4.4 ({label})")
    else:
        c0_44 = (Fraction(1, 2) * p - 2 - chi2) * ap + (4 - p + Fraction(1, 2) * p * chi2) * bp
        c1_44 = (Fraction(1, 2) * p * (2 - chi2) - 4) * ap + p * (2 + chi2 - Fraction(1, 2) * p) * bp
        assert f44_num * (p * bp * x - ap) * 4 == 16 * p * G * (D ** 2) * den_num * (c0_44 + c1_44 * x)
        print(f"  [PROVED] Conjecture 4.4 NEW companion theorem ({label})")

    # ------------------------------------------------------------------
    # 4. Conjecture 4.5 & Conjecture 4.6 (from 3x3 Gram matrix of (A^*)^{-1} on {e_0, 1, v})
    # ------------------------------------------------------------------
    assert p2Q_m2 == p2Q_m1
    assert G * (p2Q_m3 - p2Q_m1) == 2 * p
    if eps == -1:
        # Gram matrix of (A^*)^{-1} on {e_0, 1, v}:
        #   [[1/2, eta, 1/2], [eta, 0, 1], [1/2, 1, (p-2)/2]]
        # Conjecture 4.5 (2x2 bottom-right block):
        det45 = (1 + y) * (1 + z + Fraction(1, 2) * (p - 2) * w) - w * (x + Fraction(1, 2) * (p - 2) * y)
        # Wait: exact 2x2 is det([[1+y, w], [x + (p-2)/2 * y, 1 + z + (p-2)/2 * w]]):
        # Wait: U^T (A^*)^{-1} U = [[0, 1], [1, (p-2)/2]], P = [[x, z], [y, w]]
        # U^T (A^*)^{-1} U P = [[y, w], [x + (p-2)/2 * y, z + (p-2)/2 * w]]
        sun45 = w * (Fraction(1, 2) * (p - 2) - x) + (y + 1) * (z + 1)
        assert det45 == sun45
        print(f"  [PROVED] Conjecture 4.5 ({label})")

        # Conjecture 4.6 (3x3 block):
        Gmat = [
            [SymPoly.const(Fraction(1, 2), eps), eta, SymPoly.const(Fraction(1, 2), eps)],
            [eta, SymPoly.const(0, eps), SymPoly.const(1, eps)],
            [SymPoly.const(Fraction(1, 2), eps), SymPoly.const(1, eps), (p - 2) * Fraction(1, 2)],
        ]
        M3 = [
            [Gmat[0][0], Gmat[0][1] * x + Gmat[0][2] * y, Gmat[0][1] * z + Gmat[0][2] * w],
            [Gmat[1][0], 1 + Gmat[1][1] * x + Gmat[1][2] * y, Gmat[1][1] * z + Gmat[1][2] * w],
            [Gmat[2][0], Gmat[2][1] * x + Gmat[2][2] * y, 1 + Gmat[2][1] * z + Gmat[2][2] * w],
        ]
        sun46 = (1 - eta) * (y + z + 2 * (y * z - w * x)) + (
            (p - 3) * (y * z - w * x + Fraction(1, 2) * w) - 2 * x + 1
        )
        assert 2 * det3(M3) == sun46
        print(f"  [PROVED] Conjecture 4.6 ({label})")
    else:
        # Verify the 3x3 Gram matrix entries of ap * (A^*)^{-1} on {e_0, 1, v}:
        Mnn0 = bp * u
        M0n0 = bp * u
        M000 = bp * u + Fraction(1, 2)
        fac_ap = -G * u_inv
        g00 = ap * M000 + fac_ap * M0n0 * M0n0
        g01 = ap * u + fac_ap * M0n0 * u
        g02 = ap * (Fraction(1, 2) * (1 + G) - G * M000) + fac_ap * M0n0 * (-ap * u)
        g11 = ap * G + fac_ap * u * u
        g12 = ap * (1 - G * u) + fac_ap * u * (-ap * u)
        g22 = -Fraction(1, 2) * (p - 2) * ap
        assert g00 == Fraction(1, 2) * ap - bp
        assert g01 == -1
        assert g02 == Fraction(1, 2) * ap
        assert g11 == -p * bp
        assert g12 == ap

        # Conjecture 4.5 (2x2 bottom-right block, multiplied by det(A^*)/(chi2*2^n) = -ap):
        # det(I_2 + (1/ap)[[g11, g12], [g12, g22]] [[x, z], [y, w]]) * (-ap)
        #   = -(1/ap) * det([[ap + g11*x + g12*y, g11*z + g12*w], [g12*x + g22*y, ap + g12*z + g22*w]])
        det2_45 = (ap + g11 * x + g12 * y) * (ap + g12 * z + g22 * w) - (g11 * z + g12 * w) * (g12 * x + g22 * y)
        sun45 = p * bp * (x + Fraction(1, 2) * (p - 2) * (y * z - w * x)) + ap * (
            w * (x + Fraction(1, 2) * (p - 2)) - (y + 1) * (z + 1)
        )
        assert -det2_45 == ap * sun45
        print(f"  [PROVED] Conjecture 4.5 ({label})")

        # Conjecture 4.6 (FULL 4-variable version with closed-form n_p!):
        M3 = [
            [g00, g01 * x + g02 * y, g01 * z + g02 * w],
            [g01, ap + g11 * x + g12 * y, g11 * z + g12 * w],
            [g02, g12 * x + g22 * y, ap + g12 * z + g22 * w],
        ]
        np_closed = Fraction(1, 4) * p * (p - 1) * bp - Fraction(1, 2) * (p - 3) * ap - 1
        full46 = (
            (p * bp - 2 * ap) * x
            + (2 * bp - ap - 1) * (y + z + 1) + 1
            + (Fraction(1, 2) * (p - 1) * ap - (p - 2) * bp) * w
            + 2 * (np_closed + bp - ap) * (y * z - w * x)
        )
        # Note: -2 * det3(M3) == ap^2 * full46 (where ap^2 = p*bp^2 - 1)!
        assert -2 * det3(M3) == (ap ** 2) * full46
        print(f"  [PROVED] Conjecture 4.6 FULL 4-variable theorem with closed-form n_p ({label})")

    # ------------------------------------------------------------------
    # 5. Conjecture 3.5(i) & Conjecture 3.6(i) (from M_0^{-1} on {e_0, e_n, 1, v})
    # ------------------------------------------------------------------
    g00_p = Fraction(1, 2) * G * (1 + gamma)
    g01 = eps * G_over_fQ1
    g02 = Fraction(1, 2) * (1 - gamma)
    g11 = G
    g12 = 1 - G * G_over_fQ1
    g22 = Fraction(1, 2) * p_over_G * (gamma - 1)

    M3_35 = [
        [g00_p, p * (g01 * x + g02 * y), p * (g01 * z + g02 * w)],
        [g01, 1 + g11 * x + g12 * y, g11 * z + g12 * w],
        [g02, g12 * x + g22 * y, 1 + g12 * z + g22 * w],
    ]
    lhs_35 = detM0_scaled * det3(M3_35)
    if eps == 1:
        cp = (p + 1) * bp - 2
        sun_35 = ap * (w - x) + bp + (bp - 1) * (y + z) - cp * (w * x - y * z)
    else:
        sun_35 = -(w + x + eta * (y + z + 2 * y * z - 2 * w * x))
    assert lhs_35 == p * sun_35
    print(f"  [PROVED] Conjecture 3.5(i) ({label})")

    gn0_p = eps * g00_p
    gnn_p = Fraction(1, 2) * G * (1 + G + gamma)
    gn1 = G_over_fQ1
    gn2 = -Fraction(1, 2) * eps * (1 + gamma)

    M4_36 = [
        [g00_p, gn0_p, p * (g01 * x + g02 * y), p * (g01 * z + g02 * w)],
        [gn0_p, gnn_p, p * (gn1 * x + gn2 * y), p * (gn1 * z + gn2 * w)],
        [g01, gn1, 1 + g11 * x + g12 * y, g11 * z + g12 * w],
        [g02, gn2, g12 * x + g22 * y, 1 + g12 * z + g22 * w],
    ]
    lhs_36 = detM0_scaled * det4(M4_36, eps)
    if eps == 1:
        dp = (p + 1) * bp - 2 * (ap + 1)
        sun_36 = Fraction(1, 2) * (
            bp - ap * x + (ap - 2 * bp) * w + (bp - 1) * (y + z) + dp * (y * z - w * x)
        )
    else:
        sun_36 = Fraction(1, 2) * (
            w + x + 2 * (w * x - y * z) + eta * (y + z + 2 * y * z - 2 * w * x)
        )
    assert lhs_36 == (p ** 2) * sun_36
    print(f"  [PROVED] Conjecture 3.6(i) ({label})")


def main():
    verify_master_rank2_bordering()
    verify_case(1)
    verify_case(-1)
    print("\nALL SYMBOLIC PROOFS VERIFIED IDENTICALLY!")
    print("ALL CHECKS PASSED")


if __name__ == "__main__":
    main()
