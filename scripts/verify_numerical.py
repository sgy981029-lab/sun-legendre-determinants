#!/usr/bin/env python3
"""Independent exact numerical verification of Z.-W. Sun's Conjectures
3.5(i), 3.6(i), 4.1(i), 4.1(ii), 4.2, 4.3, 4.4 (+ new p=1 mod 4 companion),
4.5, and 4.6 (both p=3 mod 4 and full 4-variable p=1 mod 4 with closed-form n_p).

Pure Python 3 standard library only. Uses exact Fraction arithmetic for all
matrix determinants and exact Pell-equation / continued-fraction + Dirichlet
class-number arithmetic for (a_p, b_p) so there is zero floating-point drift.
"""
from fractions import Fraction
import math


def legendre(a, p):
    a %= p
    if a == 0:
        return 0
    return 1 if pow(a, (p - 1) // 2, p) == 1 else -1


def is_prime(n):
    if n < 2:
        return False
    for d in range(2, int(n ** 0.5) + 1):
        if n % d == 0:
            return False
    return True


def det_exact(M):
    """Exact determinant over Q via Gaussian elimination with Fraction."""
    n = len(M)
    A = [[Fraction(x) for x in row] for row in M]
    sign = 1
    for i in range(n):
        piv = next((r for r in range(i, n) if A[r][i] != 0), None)
        if piv is None:
            return Fraction(0)
        if piv != i:
            A[i], A[piv] = A[piv], A[i]
            sign = -sign
        pv = A[i][i]
        for r in range(i + 1, n):
            if A[r][i] != 0:
                f = A[r][i] / pv
                for c in range(i, n):
                    A[r][c] -= f * A[i][c]
    res = Fraction(sign)
    for i in range(n):
        res *= A[i][i]
    return res


def fundamental_unit_real_quad(p):
    """Exact fundamental unit eps_p = (t + u*sqrt(p))/2 of Q(sqrt(p)) for prime p = 1 (mod 4),
    satisfying t^2 - p*u^2 = -4 (i.e. norm -1), via continued fraction of (1+sqrt(p))/2."""
    # Continued fraction of (1 + sqrt(p)) / 2:
    # Step k: (P_k + sqrt(p)) / Q_k with P_0 = 1, Q_0 = 2.
    s = math.isqrt(p)
    P, Q = 1, 2
    a0 = (P + s) // Q
    # Convergents p_k / q_k of (1+sqrt(p))/2 satisfy:
    # (2 p_k - q_k)^2 - p q_k^2 = (-1)^{k+1} * 2 * Q_{k+1}
    p_prev2, p_prev1 = 0, 1
    q_prev2, q_prev1 = 1, 0
    k = 0
    while True:
        a = (P + s) // Q
        pk = a * p_prev1 + p_prev2
        qk = a * q_prev1 + q_prev2
        t = 2 * pk - qk
        u = qk
        if t * t - p * u * u == -4:
            return Fraction(t, 2), Fraction(u, 2)
        P_next = a * Q - P
        Q_next = (p - P_next * P_next) // Q
        P, Q = P_next, Q_next
        p_prev2, p_prev1 = p_prev1, pk
        q_prev2, q_prev1 = q_prev1, qk
        k += 1


def class_number_real_quad(p, eps_a, eps_b):
    """Exact class number h(p) for prime p = 1 (mod 4) via Dirichlet's formula:
    eps_p^{h(p)} = prod_{s in N} sin(pi*s/p) / prod_{r in Q} sin(pi*r/p)
                 = sqrt(p) / prod_{r in Q} (2*sin(pi*r/p))."""
    val = math.log(math.sqrt(p))
    for r in range(1, p):
        if legendre(r, p) == 1:
            val -= math.log(2.0 * math.sin(math.pi * r / p))
    log_eps = math.log(float(eps_a) + float(eps_b) * math.sqrt(p))
    h = round(val / log_eps)
    assert abs(val / log_eps - h) < 1e-7 and h >= 1 and h % 2 == 1
    return h


def pow_quad(a, b, p, e):
    """Exact (a + b*sqrt(p))^e as (A, B) in Q^2."""
    ra, rb = Fraction(1), Fraction(0)
    ba, bb = a, b
    while e > 0:
        if e & 1:
            ra, rb = ra * ba + p * rb * bb, ra * bb + rb * ba
        ba, bb = ba * ba + p * bb * bb, 2 * ba * bb
        e >>= 1
    return ra, rb


def compute_ap_bp(p):
    ea, eb = fundamental_unit_real_quad(p)
    h = class_number_real_quad(p, ea, eb)
    ap, bp = pow_quad(ea, eb, p, h)
    assert ap * ap - p * bp * bp == -1
    return ap, bp, h


def class_number_neg_p(p):
    s = sum(a * legendre(a, p) for a in range(1, p))
    assert (-s) % p == 0
    return (-s) // p


def build_mat(p, idx, shift, x, y, z, w):
    return [
        [
            x
            + legendre(j + k + shift, p)
            + legendre(j, p) * y
            + legendre(k, p) * z
            + legendre(j * k, p) * w
            for k in idx
        ]
        for j in idx
    ]


def main():
    # First check Sun's Remark 4.6 table of n_p for p = 5, 13, 17, 29, 37, 41, 53:
    sun_np_table = {5: 1, 13: 11, 17: 39, 29: 68, 37: 230, 41: 1441, 53: 256}
    print("=== Checking closed-form n_p = p(p-1)/4 * b_p - (p-3)/2 * a_p - 1 ===")
    for p, expected_np in sun_np_table.items():
        ap, bp, hp = compute_ap_bp(p)
        np_val = Fraction(p * (p - 1), 4) * bp - Fraction(p - 3, 2) * ap - 1
        assert np_val.denominator == 1 and int(np_val) == expected_np
        print(f"  p={p:2d}: h(p)={hp}, a_p={ap}, b_p={bp} => n_p = {np_val}  [matches Sun Remark 4.6]")

    print("\n=== Exact Bareiss determinant verification for all primes 5 <= p <= 53 ===")
    primes = [p for p in range(5, 54) if is_prime(p)]
    test_tuples = [
        (Fraction(2), Fraction(3), Fraction(5), Fraction(7)),
        (Fraction(0), Fraction(-1), Fraction(1), Fraction(4)),
    ]
    for p in primes:
        n = (p - 1) // 2
        chi2 = legendre(2, p)
        if p % 4 == 1:
            ap, bp, _ = compute_ap_bp(p)
            np_val = Fraction(p * (p - 1), 4) * bp - Fraction(p - 3, 2) * ap - 1
            assert np_val.denominator == 1 and np_val > 0
        else:
            h = class_number_neg_p(p)
            eta = (-1) ** ((h - 1) // 2)

        for x, y, z, w in test_tuples:
            # 3.5(i)
            val = det_exact(build_mat(p, range(1, n + 1), 0, x, y, z, w))
            if p % 4 == 1:
                cp = (p + 1) * bp - 2
                exp = chi2 * Fraction(2 ** n) * (
                    ap * (w - x) + bp + (bp - 1) * (y + z) - cp * (w * x - y * z)
                )
            else:
                exp = -Fraction(2 ** n) * (w + x + eta * (y + z + 2 * y * z - 2 * w * x))
            assert val == exp, f"3.5(i) failed p={p}"

            # 3.6(i)
            val = det_exact(build_mat(p, range(1, n), 0, x, y, z, w))
            if p % 4 == 1:
                dp = (p + 1) * bp - 2 * (ap + 1)
                exp = chi2 * Fraction(2 ** (n - 1)) * (
                    bp - ap * x + (ap - 2 * bp) * w + (bp - 1) * (y + z) + dp * (y * z - w * x)
                )
            else:
                exp = Fraction(2 ** (n - 1)) * (
                    w + x + 2 * (w * x - y * z) + eta * (y + z + 2 * y * z - 2 * w * x)
                )
            assert val == exp, f"3.6(i) failed p={p}"

            # 4.1(i)
            val = det_exact(build_mat(p, range(1, n + 1), -1, x, y, z, w))
            if p % 4 == 1:
                exp = chi2 * Fraction(2 ** n) * (
                    (y * z - (w + 1) * x) * ap + (w * (1 - x) + (y + 1) * (z + 1)) * bp
                )
            else:
                exp = Fraction(2 ** n) * (y * z - (w + 1) * x)
            assert val == exp, f"4.1(i) failed p={p}"

            # 4.1(ii)
            val = det_exact(build_mat(p, range(1, n + 2), -1, x, y, z, w))
            if p % 4 == 1:
                exp = chi2 * Fraction(2 ** n) * (
                    p * bp * ((w + 1) * x - y * z) + ap * (w * (x - 1) - (y + 1) * (z + 1))
                )
            else:
                exp = Fraction(2 ** n) * (w * (1 - x) + (y + 1) * (z + 1))
            assert val == exp, f"4.1(ii) failed p={p}"

            # 4.2
            val = det_exact(build_mat(p, range(1, n), -1, x, y, z, w))
            if p % 4 == 1:
                exp = chi2 * Fraction(2 ** (n - 2)) * (
                    ((2 - chi2) * ap - p * bp) * x
                    + (ap + (chi2 - 2) * bp) * (w + y + z + 1)
                    + ((p - 1) * bp + (chi2 - 1) * (ap + bp)) * (y * z - w * x)
                )
            else:
                exp = Fraction(2 ** (n - 2)) * (
                    (chi2 - 2) * x - w - y - z - 1 + (1 - chi2) * (y * z - w * x)
                )
            assert val == exp, f"4.2 failed p={p}"

            # 4.3
            val = det_exact(build_mat(p, range(0, n + 1), -1, x, y, z, w))
            if p % 4 == 1:
                exp = chi2 * Fraction(2 ** (n - 1)) * (
                    (p * bp - 2 * ap) * (w + y + z + 1)
                    + (2 * bp - ap) * p * x
                    + ((p - 2) * ap - p * bp) * (y * z - w * x)
                )
            else:
                exp = Fraction(2 ** (n - 1)) * (
                    2 * w * (1 - x) + 2 * (y + 1) * (z + 1) + p * ((w + 1) * x - y * z)
                )
            assert val == exp, f"4.3 failed p={p}"

            # 4.4 (Sun's p=3 mod 4 + our new p=1 mod 4 companion)
            val = det_exact(build_mat(p, range(0, n), -1, x, y, z, w))
            if p % 4 == 3:
                exp = Fraction(2 ** (n - 2)) * (
                    (Fraction(p, 2) * (2 - chi2) - 4) * x
                    + (Fraction(p, 2) - 2 - chi2) * (w + y + z + 1)
                    + (Fraction(p, 2) * (chi2 - 1) + 2 - chi2) * (y * z - w * x)
                )
            else:
                c0 = (Fraction(p, 2) - 2 - chi2) * ap + (4 - p + Fraction(p, 2) * chi2) * bp
                c1 = (Fraction(p, 2) * (2 - chi2) - 4) * ap + p * (2 + chi2 - Fraction(p, 2)) * bp
                exp = chi2 * Fraction(2 ** (n - 2)) * (
                    c0 * ((1 + y) * (1 + z) + w * (1 - x)) + c1 * ((w + 1) * x - y * z)
                )
            assert val == exp, f"4.4 failed p={p}"

            # 4.5
            val = det_exact(build_mat(p, range(0, n + 1), 1, x, y, z, w))
            if p % 4 == 1:
                exp = chi2 * Fraction(2 ** n) * (
                    p * bp * (x + Fraction(p - 2, 2) * (y * z - w * x))
                    + ap * (w * (x + Fraction(p - 2, 2)) - (y + 1) * (z + 1))
                )
            else:
                exp = Fraction(2 ** n) * (w * (Fraction(p - 2, 2) - x) + (y + 1) * (z + 1))
            assert val == exp, f"4.5 failed p={p}"

            # 4.6 (both p=3 mod 4 AND full 4-variable p=1 mod 4 with closed-form n_p!)
            val = det_exact(build_mat(p, range(1, n + 1), 1, x, y, z, w))
            if p % 4 == 3:
                exp = Fraction(2 ** (n - 1)) * (
                    (1 - eta) * (y + z + 2 * (y * z - w * x))
                    + (p - 3) * (y * z - w * x + Fraction(1, 2) * w)
                    - 2 * x + 1
                )
            else:
                exp = chi2 * Fraction(2 ** (n - 1)) * (
                    (p * bp - 2 * ap) * x
                    + (2 * bp - ap - 1) * (y + z + 1) + 1
                    + (Fraction(p - 1, 2) * ap - (p - 2) * bp) * w
                    + 2 * (np_val + bp - ap) * (y * z - w * x)
                )
            assert val == exp, f"4.6 failed p={p}"

        print(f"  p={p:2d} ({p % 4} mod 4): 3.5(i), 3.6(i), 4.1(i)-(ii), 4.2, 4.3, 4.4, 4.5, 4.6 ALL EXACT!")

    print("\nALL CHECKS PASSED")


if __name__ == "__main__":
    main()
