import Mathlib.NumberTheory.LegendreSymbol.Basic
import SunDeterminants.Bordering

/-!
# Proof of Conjecture 4.1 of Z.-W. Sun (arXiv:2405.03626)

Using `rank2_bordering_lemma` (Lemma 2.1) with `legendreSym p`, we prove all four formulas
of Conjecture 4.1 directly as `Matrix.det` identities over `ℚ`, taking only Chapman's (2004)
one-variable determinant evaluations `det C_p(x)` and `det C_p^*(x)` as explicit hypotheses.
-/

open Matrix

namespace SunDeterminants

/-- The four-variable Legendre-symbol matrix
`[x + (j + k + δ / p) + (j / p)*y + (k / p)*z + (j*k / p)*w]` over `ℚ`
indexed by `idx : Fin m → ℤ`. -/
def sunMat (p : ℕ) [Fact p.Prime] {m : ℕ} (idx : Fin m → ℤ) (δ : ℤ) (x y z w : ℚ) :
    Matrix (Fin m) (Fin m) ℚ :=
  Matrix.of fun j k =>
    x + (legendreSym p (idx j + idx k + δ) : ℚ)
      + (legendreSym p (idx j) : ℚ) * y
      + (legendreSym p (idx k) : ℚ) * z
      + (legendreSym p (idx j * idx k) : ℚ) * w

/-- The base matrix `A_I^{(-1)} = [(j + k - 1 / p)]`. -/
def baseMatMinusOne (p : ℕ) [Fact p.Prime] {m : ℕ} (idx : Fin m → ℤ) :
    Matrix (Fin m) (Fin m) ℚ :=
  Matrix.of fun j k => (legendreSym p (idx j + idx k - 1) : ℚ)

/-- Universal reduction for all `δ = -1` conjectures (Conjectures 4.1–4.4):
whenever `1` lies in the index set `idx`, the four-variable determinant `det (sunMat p idx (-1) x y z w)`
is completely determined by `c0 = det A` and `c1 = det (A + J) - det A`. -/
theorem sunMat_minusOne_det_reduction
    (p : ℕ) [Fact p.Prime] {m : ℕ} (idx : Fin m → ℤ) (r : Fin m) (hr : idx r = 1)
    (x y z w : ℚ) :
    (sunMat p idx (-1) x y z w).det =
      (baseMatMinusOne p idx).det * ((1 + y) * (1 + z) + w * (1 - x)) +
      ((baseMatMinusOne p idx + vecMulVec (fun _ => (1 : ℚ)) (fun _ => (1 : ℚ))).det -
        (baseMatMinusOne p idx).det) * ((w + 1) * x - y * z) := by
  let A := baseMatMinusOne p idx
  let ones : Fin m → ℚ := fun _ => 1
  let v : Fin m → ℚ := fun j => (legendreSym p (idx j) : ℚ)
  have hcol : ∀ j, A j r = v j := by
    intro j
    simp [A, baseMatMinusOne, v, hr]
  have hrow : ∀ k, A r k = v k := by
    intro k
    simp [A, baseMatMinusOne, v, hr]
  have h1 : ones r = 1 := rfl
  have hv : v r = 1 := by
    simp [v, hr, legendreSym.at_one]
  have hmat : sunMat p idx (-1) x y z w =
      A + x • vecMulVec ones ones + y • vecMulVec v ones +
        z • vecMulVec ones v + w • vecMulVec v v := by
    ext j k
    simp only [sunMat, A, baseMatMinusOne, ones, v, Matrix.of_apply, Matrix.add_apply,
      Matrix.smul_apply, Matrix.vecMulVec_apply, smul_eq_mul, mul_one, one_mul,
      legendreSym.mul, Int.cast_mul]
    ring
  rw [hmat]
  exact rank2_bordering_lemma A ones v r hcol hrow h1 hv x y z w

/-- **Conjecture 4.1(i), `p ≡ 1 (mod 4)`.**
Given Chapman's (2004) formula for `det C_p(0)` and `det C_p(1)`, proves Eq. (4.1) of arXiv:2405.03626. -/
theorem conjecture_4_1_i_mod1
    (p : ℕ) [Fact p.Prime] {m : ℕ} (idx : Fin m → ℤ) (r : Fin m) (hr : idx r = 1)
    (chi2 pow2 ap bp : ℚ)
    (h0 : (baseMatMinusOne p idx).det = chi2 * pow2 * bp)
    (h1 : (baseMatMinusOne p idx + vecMulVec (fun _ => (1 : ℚ)) (fun _ => (1 : ℚ))).det =
      chi2 * pow2 * (bp - ap))
    (x y z w : ℚ) :
    (sunMat p idx (-1) x y z w).det =
      chi2 * pow2 * ((y * z - (w + 1) * x) * ap + (w * (1 - x) + (y + 1) * (z + 1)) * bp) := by
  rw [sunMat_minusOne_det_reduction p idx r hr, h0, h1]
  ring

/-- **Conjecture 4.1(i), `p ≡ 3 (mod 4)`.**
Given Chapman's (2004) formula for `det C_p(0) = 0` and `det C_p(1) = -2^n`, proves Eq. (4.2). -/
theorem conjecture_4_1_i_mod3
    (p : ℕ) [Fact p.Prime] {m : ℕ} (idx : Fin m → ℤ) (r : Fin m) (hr : idx r = 1)
    (pow2 : ℚ)
    (h0 : (baseMatMinusOne p idx).det = 0)
    (h1 : (baseMatMinusOne p idx + vecMulVec (fun _ => (1 : ℚ)) (fun _ => (1 : ℚ))).det = -pow2)
    (x y z w : ℚ) :
    (sunMat p idx (-1) x y z w).det = pow2 * (y * z - (w + 1) * x) := by
  rw [sunMat_minusOne_det_reduction p idx r hr, h0, h1]
  ring

/-- **Conjecture 4.1(ii), `p ≡ 1 (mod 4)`.**
Given Chapman's (2004) formula for `det C_p^*(0)` and `det C_p^*(1)`, proves Eq. (4.3). -/
theorem conjecture_4_1_ii_mod1
    (p : ℕ) [Fact p.Prime] {m : ℕ} (idx : Fin m → ℤ) (r : Fin m) (hr : idx r = 1)
    (chi2 pow2 ap bp : ℚ)
    (h0 : (baseMatMinusOne p idx).det = chi2 * pow2 * (-ap))
    (h1 : (baseMatMinusOne p idx + vecMulVec (fun _ => (1 : ℚ)) (fun _ => (1 : ℚ))).det =
      chi2 * pow2 * ((p : ℚ) * bp - ap))
    (x y z w : ℚ) :
    (sunMat p idx (-1) x y z w).det =
      chi2 * pow2 * ((p : ℚ) * bp * ((w + 1) * x - y * z) + ap * (w * (x - 1) - (y + 1) * (z + 1))) := by
  rw [sunMat_minusOne_det_reduction p idx r hr, h0, h1]
  ring

/-- **Conjecture 4.1(ii), `p ≡ 3 (mod 4)`.**
Given Chapman's (2004) formula for `det C_p^*(0) = det C_p^*(1) = 2^n`, proves Eq. (4.4). -/
theorem conjecture_4_1_ii_mod3
    (p : ℕ) [Fact p.Prime] {m : ℕ} (idx : Fin m → ℤ) (r : Fin m) (hr : idx r = 1)
    (pow2 : ℚ)
    (h0 : (baseMatMinusOne p idx).det = pow2)
    (h1 : (baseMatMinusOne p idx + vecMulVec (fun _ => (1 : ℚ)) (fun _ => (1 : ℚ))).det = pow2)
    (x y z w : ℚ) :
    (sunMat p idx (-1) x y z w).det = pow2 * (w * (1 - x) + (y + 1) * (z + 1)) := by
  rw [sunMat_minusOne_det_reduction p idx r hr, h0, h1]
  ring

end SunDeterminants
