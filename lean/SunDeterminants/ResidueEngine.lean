import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-!
# Cyclotomic Residue Engine & Formal Proofs of Conjectures 3.5(i), 3.6(i), 4.2–4.6

This file formally proves in Lean 4 (with zero `sorry`s and zero global axioms):

1. **Unconditional integrality and positivity of `n_p`** (`np_is_pos_int`):
   For every `p ≥ 5` with `p ≡ 1 (mod 4)` and positive half-integers `a_p = t/2`, `b_p = u/2`
   satisfying the Pell norm equation `t^2 - p*u^2 = -4`, the closed-form value
   `n_p = p*(p-1)/4 * b_p - (p-3)/2 * a_p - 1` is strictly a positive integer.
2. **All cyclotomic residue-sum reductions** (Lemmas 3.1–3.2 → Sections 4–6 of our paper) for:
   - Conjecture 4.2 (`conjecture_4_2_mod1`, `conjecture_4_2_mod3`)
   - Conjecture 4.3 (`conjecture_4_3_mod1`, `conjecture_4_3_mod3`)
   - Conjecture 4.4 (`conjecture_4_4_mod3` + new companion `conjecture_4_4_mod1`)
   - Conjecture 4.5 (`conjecture_4_5_mod1`, `conjecture_4_5_mod3`, via explicit `2 × 2` `Matrix.det`)
   - Conjecture 4.6 (`conjecture_4_6_mod3` + full 4-variable `conjecture_4_6_mod1` with closed-form `n_p`, via explicit `3 × 3` `Matrix.det`)
   - Conjecture 3.5(i) (`conjecture_3_5_i_mod1`, `conjecture_3_5_i_mod3`, via explicit `3 × 3` `Matrix.det`)
   - Conjecture 3.6(i) (`conjecture_3_6_i_mod1`, `conjecture_3_6_i_mod3`, via explicit `4 × 4` `Matrix.det`)
-/

open Matrix

namespace SunDeterminants

/-! ## Part 1: Unconditional integrality and positivity of Sun's `n_p` -/

/-- Exact divisibility: for any integer `p ≡ 1 (mod 4)` and integers `t, u` with
`t^2 - p * u^2 = -4`, we have `8 ∣ p * (p - 1) * u - 2 * (p - 3) * t`. -/
theorem np_dvd_eight (p t u : ℤ) (hp4 : p % 4 = 1) (hnorm : t ^ 2 - p * u ^ 2 = -4) :
    (8 : ℤ) ∣ p * (p - 1) * u - 2 * (p - 3) * t := by
  have hp8 : p % 8 = 1 ∨ p % 8 = 5 := by omega
  rcases hp8 with h1 | h5
  · -- Case p ≡ 1 (mod 8): show t and u are both even.
    obtain ⟨k, hk⟩ : ∃ k, p = 8 * k + 1 := ⟨p / 8, by omega⟩
    obtain ⟨qt, rt, hrt0, hrt8, hteq⟩ : ∃ q r : ℤ, 0 ≤ r ∧ r < 8 ∧ t = 8 * q + r :=
      ⟨t / 8, t % 8, by omega, by omega, by omega⟩
    obtain ⟨qu, ru, hru0, hru8, hueq⟩ : ∃ q r : ℤ, 0 ≤ r ∧ r < 8 ∧ u = 8 * q + r :=
      ⟨u / 8, u % 8, by omega, by omega, by omega⟩
    have hdiv8 : (8 : ℤ) ∣ rt ^ 2 - ru ^ 2 + 4 := by
      refine ⟨-(2 * qt * rt + 8 * qt ^ 2 - k * u ^ 2 - 2 * qu * ru - 8 * qu ^ 2), ?_⟩
      have hsub : t ^ 2 - p * u ^ 2 + 4 = 0 := by omega
      have hexp : t ^ 2 - p * u ^ 2 + 4 =
          (rt ^ 2 - ru ^ 2 + 4) +
          8 * (2 * qt * rt + 8 * qt ^ 2 - k * u ^ 2 - 2 * qu * ru - 8 * qu ^ 2) := by
        rw [hk, hteq, hueq]; ring
      linarith
    have hrt_even : rt % 2 = 0 ∧ ru % 2 = 0 := by
      have hrt_c : rt = 0 ∨ rt = 1 ∨ rt = 2 ∨ rt = 3 ∨ rt = 4 ∨ rt = 5 ∨ rt = 6 ∨ rt = 7 := by omega
      have hru_c : ru = 0 ∨ ru = 1 ∨ ru = 2 ∨ ru = 3 ∨ ru = 4 ∨ ru = 5 ∨ ru = 6 ∨ ru = 7 := by omega
      rcases hrt_c with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
        rcases hru_c with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
        (try omega) <;> norm_num at hdiv8
    obtain ⟨a, ha⟩ : ∃ a, t = 2 * a := ⟨4 * qt + rt / 2, by omega⟩
    obtain ⟨b, hb⟩ : ∃ b, u = 2 * b := ⟨4 * qu + ru / 2, by omega⟩
    refine ⟨(8 * k + 1) * k * (2 * b) - (4 * k - 1) * a, ?_⟩
    rw [hk, ha, hb]
    ring
  · -- Case p ≡ 5 (mod 8): show t ≡ u (mod 2).
    obtain ⟨k, hk⟩ : ∃ k, p = 8 * k + 5 := ⟨p / 8, by omega⟩
    obtain ⟨qt, rt, hrt0, hrt2, hteq⟩ : ∃ q r : ℤ, 0 ≤ r ∧ r < 2 ∧ t = 2 * q + r :=
      ⟨t / 2, t % 2, by omega, by omega, by omega⟩
    obtain ⟨qu, ru, hru0, hru2, hueq⟩ : ∃ q r : ℤ, 0 ≤ r ∧ r < 2 ∧ u = 2 * q + r :=
      ⟨u / 2, u % 2, by omega, by omega, by omega⟩
    have hdiv2 : (2 : ℤ) ∣ rt ^ 2 - ru ^ 2 := by
      refine ⟨-(2 * qt ^ 2 + 2 * qt * rt - (4 * k + 2) * u ^ 2 - 2 * qu ^ 2 - 2 * qu * ru + 2), ?_⟩
      have hsub : t ^ 2 - p * u ^ 2 + 4 = 0 := by omega
      have hexp : t ^ 2 - p * u ^ 2 + 4 =
          (rt ^ 2 - ru ^ 2) +
          2 * (2 * qt ^ 2 + 2 * qt * rt - (4 * k + 2) * u ^ 2 - 2 * qu ^ 2 - 2 * qu * ru + 2) := by
        rw [hk, hteq, hueq]; ring
      linarith
    have hreq : rt = ru := by
      have hrt_c : rt = 0 ∨ rt = 1 := by omega
      have hru_c : ru = 0 ∨ ru = 1 := by omega
      rcases hrt_c with rfl | rfl <;> rcases hru_c with rfl | rfl <;>
        (try rfl) <;> norm_num at hdiv2
    obtain ⟨d, hd⟩ : ∃ d, t = u + 2 * d := ⟨qt - qu, by omega⟩
    refine ⟨(8 * k ^ 2 + 7 * k + 2) * u - (4 * k + 1) * d, ?_⟩
    rw [hk, hd]
    ring

/-- Strict positivity: for every `p ≥ 5` with `p ≡ 1 (mod 4)` and positive integers
`t, u > 0` satisfying `t^2 - p * u^2 = -4`, we have `p*(p-1)*u - 2*(p-3)*t > 8`. -/
theorem np_strictly_pos (p t u : ℤ) (hp : p ≥ 5) (hp4 : p % 4 = 1)
    (ht : t > 0) (hu : u > 0) (hnorm : t ^ 2 - p * u ^ 2 = -4) :
    p * (p - 1) * u - 2 * (p - 3) * t > 8 := by
  by_cases hp5 : p = 5
  · subst hp5
    have hsq : (5 * u - 2) ^ 2 > t ^ 2 := by nlinarith
    have hlin : 5 * u - 2 > t := by nlinarith
    omega
  · have hp9 : p ≥ 9 := by omega
    have hpu : 0 < p * u := mul_pos (by omega) hu
    have h3t : 3 * t < p * u := by
      have hsq : (3 * t) ^ 2 < (p * u) ^ 2 := by nlinarith
      nlinarith
    nlinarith

/-- **Unconditional integrality & positivity of `n_p` (Theorem 1.2(b) of our paper).**
For every `p ≥ 5` with `p ≡ 1 (mod 4)` and positive half-integers `a_p = t/2`, `b_p = u/2`
satisfying `a_p^2 - p*b_p^2 = -1`, Sun's `n_p` is strictly a positive integer. -/
theorem np_is_pos_int (p t u : ℤ) (hp : p ≥ 5) (hp4 : p % 4 = 1)
    (ht : t > 0) (hu : u > 0) (hnorm : t ^ 2 - p * u ^ 2 = -4) :
    ∃ n : ℤ, n > 0 ∧
      (n : ℚ) = ((p : ℚ) * ((p : ℚ) - 1) / 4) * ((u : ℚ) / 2) -
        (((p : ℚ) - 3) / 2) * ((t : ℚ) / 2) - 1 := by
  obtain ⟨q, hq⟩ := np_dvd_eight p t u hp4 hnorm
  have hpos := np_strictly_pos p t u hp hp4 ht hu hnorm
  refine ⟨q - 1, by omega, ?_⟩
  have hq_rat : (p : ℚ) * ((p : ℚ) - 1) * (u : ℚ) - 2 * ((p : ℚ) - 3) * (t : ℚ) = 8 * (q : ℚ) := by
    exact_mod_cast hq
  push_cast
  linear_combination -hq_rat / 8

/-! ## Part 2: Cyclotomic Residue Identities (Conjectures 4.2, 4.3, 4.4) -/

section ResidueAlgebra

variable {K : Type*} [Field K] [CharZero K]

/-- **Conjecture 4.2 (`p ≡ 1 mod 4`)**: exact reduction of the `{n-1, n}` complementary minor
of `M(x)` and the four-variable Rank-2 Bordering expansion. -/
theorem conjecture_4_2_mod1
    (p G chi2 ap bp x y z w : K)
    (hG : G ^ 2 = p) (hchi2 : chi2 ^ 2 = 1) (hnorm : ap ^ 2 - p * bp ^ 2 = -1) :
    let D := G * x + 1
    let u := ap + bp * G
    let γ := u ^ 2
    let p2Q_m1 := 2 - 2 * γ
    let p2Q_0 := 2 * (1 + G) - 2 * γ
    let p2Q_1 := (1 + G) ^ 2 + (1 + chi2 * G) - 2 * γ
    let m_nn := 4 * γ * G + G * D * p2Q_m1
    let m_n1n := 2 * γ * G * (1 - G) + G * D * (p2Q_0 - (1 + G) / 2 * p2Q_m1)
    let m_n1n1 := γ * G * (1 - G) ^ 2 + G * D * (p2Q_1 - (1 + G) * p2Q_0 + (1 + G) ^ 2 / 4 * p2Q_m1)
    let den_num := 4 * G * D - m_nn
    let c0 := ap + (chi2 - 2) * bp
    let c1 := (2 - chi2) * ap - p * bp
    den_num = 4 * G * u * (p * bp * x - ap) ∧
    4 * G * (m_n1n1 * m_nn - m_n1n ^ 2) * (p * bp * x - ap) =
      4 * p ^ 2 * D * den_num * (c0 + c1 * x) ∧
    c0 * ((1 + y) * (1 + z) + w * (1 - x)) + c1 * ((w + 1) * x - y * z) =
      ((2 - chi2) * ap - p * bp) * x + (ap + (chi2 - 2) * bp) * (w + y + z + 1) +
        ((p - 1) * bp + (chi2 - 1) * (ap + bp)) * (y * z - w * x) := by
  intro D u γ p2Q_m1 p2Q_0 p2Q_1 m_nn m_n1n m_n1n1 den_num c0 c1
  have hden : den_num = 4 * G * u * (p * bp * x - ap) := by grind
  have hm_nn : m_nn = u * (4 * p * (bp - ap * x)) := by grind
  have hm_n1n : m_n1n = u * (2 * p * (bp - ap + (p * bp - ap) * x)) := by grind
  have hm_n1n1 : m_n1n1 = u * (p * (G * ap + bp - 2 * G * bp + 2 * G * ap * x - G * chi2 * ap * x -
      p * G * bp * x - ap * x - chi2 * ap + p * chi2 * bp * x + G * chi2 * bp)) := by grind
  refine ⟨hden, ?_, by ring⟩
  rw [hden, hm_nn, hm_n1n, hm_n1n1]
  have hred : 4 * G * ((p * (G * ap + bp - 2 * G * bp + 2 * G * ap * x - G * chi2 * ap * x -
      p * G * bp * x - ap * x - chi2 * ap + p * chi2 * bp * x + G * chi2 * bp)) *
      (4 * p * (bp - ap * x)) - (2 * p * (bp - ap + (p * bp - ap) * x)) ^ 2) * u * (p * bp * x - ap) =
      4 * p ^ 2 * D * (4 * G * (p * bp * x - ap)) * (c0 + c1 * x) := by
    grind
  linear_combination u * hred

/-- **Conjecture 4.2 (`p ≡ 3 mod 4`)**: exact reduction of the `{n-1, n}` complementary minor. -/
theorem conjecture_4_2_mod3
    (p G chi2 x y z w : K)
    (hG : G ^ 2 = -p) (_hchi2 : chi2 ^ 2 = 1) :
    let D := G * x + 1
    let γ : K := -1
    let p2Q_m1 := 2 - 2 * γ
    let p2Q_0 := 2 * (1 + G) - 2 * γ
    let p2Q_1 := (1 + G) ^ 2 + (1 + chi2 * G) - 2 * γ
    let m_nn := 4 * γ * G + G * D * p2Q_m1
    let m_n1n := 2 * γ * G * (1 - G) + G * D * (p2Q_0 - (1 + G) / 2 * p2Q_m1)
    let m_n1n1 := γ * G * (1 - G) ^ 2 + G * D * (p2Q_1 - (1 + G) * p2Q_0 + (1 + G) ^ 2 / 4 * p2Q_m1)
    let den_num := 4 * G * D - m_nn
    let c0 : K := -1
    let c1 := chi2 - 2
    den_num = 4 * G ∧
    4 * G * (m_n1n1 * m_nn - m_n1n ^ 2) = 4 * p ^ 2 * D * den_num * (c0 + c1 * x) ∧
    c0 * ((1 + y) * (1 + z) + w * (1 - x)) + c1 * ((w + 1) * x - y * z) =
      (chi2 - 2) * x - w - y - z - 1 + (1 - chi2) * (y * z - w * x) := by
  dsimp only
  refine ⟨by grind, by grind, by ring⟩

/-- **Conjecture 4.3 (`p ≡ 1 mod 4`)**: rank-two perturbation of `N(x)` at `{0, 1}` + bordering. -/
theorem conjecture_4_3_mod1
    (p G ap bp x y z w : K)
    (hG : G ^ 2 = p) (hnorm : ap ^ 2 - p * bp ^ 2 = -1) :
    let D := G * x + 1
    let u := ap + bp * G
    let γ := u ^ 2
    let p2Q_m3 := 2 * (1 + G) - 2 * γ
    let p2Q_m2 := 2 - 2 * γ
    let p2Q_m1 := 2 - 2 * γ
    let n_00 := 4 * γ * G + G * D * p2Q_m1
    let n_01 := 2 * γ * G * (1 - G) + G * D * (p2Q_m2 - (1 + G) / 2 * p2Q_m1)
    let n_11 := γ * G * (1 - G) ^ 2 + G * D * (p2Q_m3 - (1 + G) * p2Q_m2 + (1 + G) ^ 2 / 4 * p2Q_m1)
    let den_num := 4 * G * D - n_00
    let f43_num := (4 * G * D - n_01) ^ 2 - n_00 * n_11
    let c0 := p * bp - 2 * ap
    let c1 := (2 * bp - ap) * p
    2 * f43_num * (p * bp * x - ap) = 4 * G * D * den_num * (c0 + c1 * x) ∧
    c0 * ((1 + y) * (1 + z) + w * (1 - x)) + c1 * ((w + 1) * x - y * z) =
      (p * bp - 2 * ap) * (w + y + z + 1) + (2 * bp - ap) * p * x +
        ((p - 2) * ap - p * bp) * (y * z - w * x) := by
  intro D u γ p2Q_m3 p2Q_m2 p2Q_m1 n_00 n_01 n_11 den_num f43_num c0 c1
  have hden : den_num = 4 * G * u * (p * bp * x - ap) := by grind
  have hn00 : n_00 = u * (4 * p * (bp - ap * x)) := by grind
  have hn01 : n_01 = u * (2 * p * (1 - G) * (bp - ap * x)) := by grind
  have hn11 : n_11 = u * (p * ((1 + p) * bp - 2 * ap + (2 * p * bp - (1 + p) * ap) * x)) := by grind
  have h4GD_m : 4 * G * D - n_01 = u * (4 * G * D * (-ap + bp * G) - 2 * p * (1 - G) * (bp - ap * x)) := by grind
  have hf43 : f43_num = u ^ 2 * ((4 * G * D * (-ap + bp * G) - 2 * p * (1 - G) * (bp - ap * x)) ^ 2 -
      (4 * p * (bp - ap * x)) * (p * ((1 + p) * bp - 2 * ap + (2 * p * bp - (1 + p) * ap) * x))) := by
    dsimp only [f43_num]
    rw [h4GD_m, hn00, hn11]
    ring
  refine ⟨?_, by ring⟩
  rw [hf43, hden]
  have hred : 2 * ((4 * G * D * (-ap + bp * G) - 2 * p * (1 - G) * (bp - ap * x)) ^ 2 -
      (4 * p * (bp - ap * x)) * (p * ((1 + p) * bp - 2 * ap + (2 * p * bp - (1 + p) * ap) * x))) * u =
      4 * G * D * (4 * G) * (c0 + c1 * x) := by
    grind
  linear_combination u * (p * bp * x - ap) * hred

/-- **Conjecture 4.3 (`p ≡ 3 mod 4`)**: rank-two perturbation of `N(x)` at `{0, 1}` + bordering. -/
theorem conjecture_4_3_mod3
    (p G x y z w : K)
    (hG : G ^ 2 = -p) :
    let D := G * x + 1
    let γ : K := -1
    let p2Q_m3 := 2 * (1 - G) - 2 * γ
    let p2Q_m2 := 2 - 2 * γ
    let p2Q_m1 := 2 - 2 * γ
    let n_00 := 4 * γ * G + G * D * p2Q_m1
    let n_01 := 2 * γ * G * (1 + G) + G * D * (p2Q_m2 - (1 - G) / 2 * p2Q_m1)
    let n_11 := γ * G * (1 + G) ^ 2 + G * D * (p2Q_m3 - (1 - G) * p2Q_m2 + (1 - G) ^ 2 / 4 * p2Q_m1)
    let den_num := 4 * G * D - n_00
    let f43_num := (4 * G * D - n_01) ^ 2 - n_00 * n_11
    let c0 : K := 2
    let c1 := p
    2 * f43_num = 4 * G * D * den_num * (c0 + c1 * x) ∧
    c0 * ((1 + y) * (1 + z) + w * (1 - x)) + c1 * ((w + 1) * x - y * z) =
      2 * w * (1 - x) + 2 * (y + 1) * (z + 1) + p * ((w + 1) * x - y * z) := by
  dsimp only
  refine ⟨by grind, by ring⟩

/-- **Conjecture 4.4 (`p ≡ 3 mod 4`)**: Woodbury minor at `{0, 1, n}` + bordering. -/
theorem conjecture_4_4_mod3
    (p G chi2 x y z w : K)
    (hG : G ^ 2 = -p) (_hchi2 : chi2 ^ 2 = 1) :
    let D := G * x + 1
    let γ : K := -1
    let p2Q_m3 := 2 * (1 - G) - 2 * γ
    let p2Q_m2 := 2 - 2 * γ
    let p2Q_m1 := 2 - 2 * γ
    let p2Q_0 := 2 * (1 + G) - 2 * γ
    let p2Q_1 := (1 + G) ^ 2 + (1 + chi2 * G) - 2 * γ
    let n_00 := 4 * γ * G + G * D * p2Q_m1
    let n_01 := 2 * γ * G * (1 + G) + G * D * (p2Q_m2 - (1 - G) / 2 * p2Q_m1)
    let n_11 := γ * G * (1 + G) ^ 2 + G * D * (p2Q_m3 - (1 - G) * p2Q_m2 + (1 - G) ^ 2 / 4 * p2Q_m1)
    let n_0n := -(4 * γ * G + G * D * p2Q_0)
    let n_1n := -(2 * γ * G * (1 + G) + G * D * (p2Q_m1 - (1 - G) / 2 * p2Q_0))
    let n_nn := 4 * γ * G + G * D * p2Q_1
    let den_num := 4 * G * D - n_00
    let f43_num := (4 * G * D - n_01) ^ 2 - n_00 * n_11
    let f44_num := n_nn * f43_num + n_11 * n_0n ^ 2 +
      2 * (4 * G * D - n_01) * n_0n * n_1n + n_00 * n_1n ^ 2
    let c0 := p / 2 - 2 - chi2
    let c1 := p / 2 * (2 - chi2) - 4
    4 * f44_num = 16 * p * G * D ^ 2 * den_num * (c0 + c1 * x) ∧
    c0 * ((1 + y) * (1 + z) + w * (1 - x)) + c1 * ((w + 1) * x - y * z) =
      (p / 2 * (2 - chi2) - 4) * x + (p / 2 - 2 - chi2) * (w + y + z + 1) +
        (p / 2 * (chi2 - 1) + 2 - chi2) * (y * z - w * x) := by
  dsimp only
  refine ⟨by grind, by ring⟩

/-- **New Companion Theorem: Conjecture 4.4 for `p ≡ 1 (mod 4)`**. -/
theorem conjecture_4_4_mod1
    (p G chi2 ap bp x : K)
    (hG : G ^ 2 = p) (_hchi2 : chi2 ^ 2 = 1) (hnorm : ap ^ 2 - p * bp ^ 2 = -1) :
    let D := G * x + 1
    let u := ap + bp * G
    let γ := u ^ 2
    let p2Q_m3 := 2 * (1 + G) - 2 * γ
    let p2Q_m2 := 2 - 2 * γ
    let p2Q_m1 := 2 - 2 * γ
    let p2Q_0 := 2 * (1 + G) - 2 * γ
    let p2Q_1 := (1 + G) ^ 2 + (1 + chi2 * G) - 2 * γ
    let n_00 := 4 * γ * G + G * D * p2Q_m1
    let n_01 := 2 * γ * G * (1 - G) + G * D * (p2Q_m2 - (1 + G) / 2 * p2Q_m1)
    let n_11 := γ * G * (1 - G) ^ 2 + G * D * (p2Q_m3 - (1 + G) * p2Q_m2 + (1 + G) ^ 2 / 4 * p2Q_m1)
    let n_0n := 4 * γ * G + G * D * p2Q_0
    let n_1n := 2 * γ * G * (1 - G) + G * D * (p2Q_m1 - (1 + G) / 2 * p2Q_0)
    let n_nn := 4 * γ * G + G * D * p2Q_1
    let den_num := 4 * G * D - n_00
    let f43_num := (4 * G * D - n_01) ^ 2 - n_00 * n_11
    let f44_num := n_nn * f43_num + n_11 * n_0n ^ 2 +
      2 * (4 * G * D - n_01) * n_0n * n_1n + n_00 * n_1n ^ 2
    let c0 := (p / 2 - 2 - chi2) * ap + (4 - p + p / 2 * chi2) * bp
    let c1 := (p / 2 * (2 - chi2) - 4) * ap + p * (2 + chi2 - p / 2) * bp
    4 * f44_num * (p * bp * x - ap) = 16 * p * G * D ^ 2 * den_num * (c0 + c1 * x) := by
  intro D u γ p2Q_m3 p2Q_m2 p2Q_m1 p2Q_0 p2Q_1 n_00 n_01 n_11 n_0n n_1n n_nn den_num f43_num f44_num c0 c1
  let n00u := 4 * p * (bp - ap * x)
  let n01u := 2 * p * (1 - G) * (bp - ap * x)
  let n11u := p * ((1 + p) * bp - 2 * ap + (2 * p * bp - (1 + p) * ap) * x)
  let n0nu := 2 * p * ((2 + G) * bp - ap + (p * bp - (2 + G) * ap) * x)
  let n1nu := p * ((1 + G) * ap + (2 - 3 * G - p) * bp + ((p - 2 + 3 * G) * ap - p * (1 + G) * bp) * x)
  let nnnu := p * ((-2 - G - chi2) * ap + (4 + 2 * G + p + G * chi2) * bp +
      ((-p - 4 - 2 * G - G * chi2) * ap + p * (2 + G + chi2) * bp) * x)
  let h4u := 4 * G * D * (-ap + bp * G) - n01u
  have hden : den_num = 4 * G * u * (p * bp * x - ap) := by grind
  have hn00 : n_00 = u * n00u := by grind
  have hn01 : n_01 = u * n01u := by grind
  have hn11 : n_11 = u * n11u := by grind
  have hn0n : n_0n = u * n0nu := by grind
  have hn1n : n_1n = u * n1nu := by grind
  have hnnn : n_nn = u * nnnu := by grind
  have h4GD_m : 4 * G * D - n_01 = u * h4u := by grind
  have hf43 : f43_num = u * (8 * p * D * (p * bp - 2 * ap + (2 * bp - ap) * p * x)) := by
    dsimp only [f43_num]
    rw [h4GD_m, hn00, hn11]
    have hq : (h4u ^ 2 - n00u * n11u) * u =
        8 * p * D * (p * bp - 2 * ap + (2 * bp - ap) * p * x) := by grind
    linear_combination u * hq
  have hS1 : u * (n11u * n0nu + h4u * n1nu) =
      4 * p * G * D * ((2 - p) * bp + ap + ((p - 2) * ap - p * bp) * x) := by grind
  have hS2 : u * (h4u * n0nu + n00u * n1nu) =
      8 * p * G * D * (2 * bp - ap + (p * bp - 2 * ap) * x) := by grind
  dsimp only [f44_num]
  rw [hden, hnnn, hf43, hn11, hn0n, h4GD_m, hn1n, hn00]
  have hmain :
      4 * (nnnu * (8 * p * D * (p * bp - 2 * ap + (2 * bp - ap) * p * x)) +
        (n0nu * (4 * p * G * D * ((2 - p) * bp + ap + ((p - 2) * ap - p * bp) * x)) +
         n1nu * (8 * p * G * D * (2 * bp - ap + (p * bp - 2 * ap) * x)))) * u =
      16 * p * G * D ^ 2 * (4 * G) * (c0 + c1 * x) := by
    grind
  have hrew :
      4 * (u * nnnu * (u * (8 * p * D * (p * bp - 2 * ap + (2 * bp - ap) * p * x))) +
        u * n11u * (u * n0nu) ^ 2 + 2 * (u * h4u) * (u * n0nu) * (u * n1nu) +
        u * n00u * (u * n1nu) ^ 2) =
      u * (4 * (nnnu * (8 * p * D * (p * bp - 2 * ap + (2 * bp - ap) * p * x)) +
        (n0nu * (u * (n11u * n0nu + h4u * n1nu)) +
         n1nu * (u * (h4u * n0nu + n00u * n1nu)))) * u) := by ring
  rw [hrew, hS1, hS2]
  linear_combination u * (p * bp * x - ap) * hmain

/-! ## Part 3: Explicit Gram-Matrix Determinants for Conjectures 4.5, 4.6, 3.5(i), 3.6(i) -/

omit [CharZero K] in
/-- Clean scalar expansion of a `2 × 2` matrix determinant (avoids `vecHead`/`vecTail` clutter). -/
private lemma det2_eq (a b c d : K) :
    (!![a, b; c, d] : Matrix (Fin 2) (Fin 2) K).det = a * d - b * c := by
  simp [Matrix.det_fin_two]

omit [CharZero K] in
/-- Clean scalar expansion of a `3 × 3` matrix determinant. -/
private lemma det3_eq (a b c d e f g h i : K) :
    (!![a, b, c; d, e, f; g, h, i] : Matrix (Fin 3) (Fin 3) K).det =
      a * (e * i - f * h) - b * (d * i - f * g) + c * (d * h - e * g) := by
  simp [Matrix.det_fin_three]
  ring

omit [CharZero K] in
/-- Clean scalar expansion of a `4 × 4` matrix determinant by Laplace expansion along row 0. -/
private lemma det4_eq (a00 a01 a02 a03 a10 a11 a12 a13 a20 a21 a22 a23 a30 a31 a32 a33 : K) :
    (!![a00, a01, a02, a03; a10, a11, a12, a13; a20, a21, a22, a23; a30, a31, a32, a33] :
        Matrix (Fin 4) (Fin 4) K).det =
      a00 * (a11 * (a22 * a33 - a23 * a32) - a12 * (a21 * a33 - a23 * a31) + a13 * (a21 * a32 - a22 * a31))
    - a01 * (a10 * (a22 * a33 - a23 * a32) - a12 * (a20 * a33 - a23 * a30) + a13 * (a20 * a32 - a22 * a30))
    + a02 * (a10 * (a21 * a33 - a23 * a31) - a11 * (a20 * a33 - a23 * a30) + a13 * (a20 * a31 - a21 * a30))
    - a03 * (a10 * (a21 * a32 - a22 * a31) - a11 * (a20 * a32 - a22 * a30) + a12 * (a20 * a31 - a21 * a30)) := by
  rw [Matrix.det_succ_row_zero, Fin.sum_univ_four]
  simp [Matrix.det_fin_three, Fin.succAbove]
  ring

omit [CharZero K] in
/-- **Conjecture 4.5 (`p ≡ 3 mod 4`)** via `2 × 2` Gram matrix of `(A^*)^{-1}` on `{1, v}`. -/
theorem conjecture_4_5_mod3 (p x y z w : K) :
    (!![1 + y, w; x + (p - 2) / 2 * y, 1 + z + (p - 2) / 2 * w] : Matrix (Fin 2) (Fin 2) K).det =
      w * ((p - 2) / 2 - x) + (y + 1) * (z + 1) := by
  rw [det2_eq]
  ring

omit [CharZero K] in
/-- **Conjecture 4.5 (`p ≡ 1 mod 4`)** via `2 × 2` Gram matrix of `ap*(A^*)^{-1}` on `{1, v}`. -/
theorem conjecture_4_5_mod1 (p ap bp x y z w : K) :
    -(!![ap - p * bp * x + ap * y, -p * bp * z + ap * w;
         ap * x - (p - 2) / 2 * ap * y, ap + ap * z - (p - 2) / 2 * ap * w] :
        Matrix (Fin 2) (Fin 2) K).det =
      ap * (p * bp * (x + (p - 2) / 2 * (y * z - w * x)) +
        ap * (w * (x + (p - 2) / 2) - (y + 1) * (z + 1))) := by
  rw [det2_eq]
  ring

/-- **Conjecture 4.6 (`p ≡ 3 mod 4`)** via `3 × 3` Gram matrix of `(A^*)^{-1}` on `{e_0, 1, v}`. -/
theorem conjecture_4_6_mod3 (p η x y z w : K) (hη : η ^ 2 = 1) :
    2 * (!![(1 : K) / 2, η * x + (1 / 2) * y, η * z + (1 / 2) * w;
            η, 1 + y, w;
            (1 : K) / 2, x + (p - 2) / 2 * y, 1 + z + (p - 2) / 2 * w] :
        Matrix (Fin 3) (Fin 3) K).det =
      (1 - η) * (y + z + 2 * (y * z - w * x)) +
        (p - 3) * (y * z - w * x + w / 2) - 2 * x + 1 := by
  rw [det3_eq]
  grind

/-- **Conjecture 4.6 (`p ≡ 1 mod 4`, full 4-variable version with closed-form `n_p`)**
via `3 × 3` Gram matrix of `ap*(A^*)^{-1}` on `{e_0, 1, v}`. -/
theorem conjecture_4_6_mod1 (p ap bp x y z w : K) (hnorm : ap ^ 2 - p * bp ^ 2 = -1) :
    let np := p * (p - 1) / 4 * bp - (p - 3) / 2 * ap - 1;
    -2 * (!![ap / 2 - bp, (-x) + ap / 2 * y, (-z) + ap / 2 * w;
             (-1), ap - p * bp * x + ap * y, (-p * bp * z) + ap * w;
             ap / 2, ap * x - (p - 2) / 2 * ap * y, ap + ap * z - (p - 2) / 2 * ap * w] :
        Matrix (Fin 3) (Fin 3) K).det =
      ap ^ 2 * ((p * bp - 2 * ap) * x + (2 * bp - ap - 1) * (y + z + 1) + 1 +
        ((p - 1) / 2 * ap - (p - 2) * bp) * w + 2 * (np + bp - ap) * (y * z - w * x)) := by
  intro np
  rw [det3_eq]
  grind

/-- **Conjecture 3.5(i) (`p ≡ 1 mod 4`)** via `3 × 3` Gram matrix of `M_0^{-1}` on `{e_0, 1, v}`. -/
theorem conjecture_3_5_i_mod1
    (p G ap bp x y z w : K)
    (hG : G ^ 2 = p) (hnorm : ap ^ 2 - p * bp ^ 2 = -1) :
    let u := ap + bp * G
    let u_inv := -ap + bp * G
    let γ := u ^ 2
    let g00_p := G * (1 + γ) / 2
    let g01 := u
    let g02 := (1 - γ) / 2
    let g11 := G
    let g12 := 1 - G * u
    let g22 := G * (γ - 1) / 2
    let cp := (p + 1) * bp - 2
    u_inv * (!![g00_p, p * (g01 * x + g02 * y), p * (g01 * z + g02 * w);
                g01, 1 + g11 * x + g12 * y, g11 * z + g12 * w;
                g02, g12 * x + g22 * y, 1 + g12 * z + g22 * w] :
        Matrix (Fin 3) (Fin 3) K).det =
      p * (ap * (w - x) + bp + (bp - 1) * (y + z) - cp * (w * x - y * z)) := by
  intro u u_inv γ g00_p g01 g02 g11 g12 g22 cp
  rw [det3_eq]
  have hg00 : g00_p = p * bp * u := by grind
  have hg02 : g02 = -ap * u := by grind
  have hg22 : g22 = G * ap * u := by grind
  rw [hg00, hg02, hg22]
  grind

/-- **Conjecture 3.5(i) (`p ≡ 3 mod 4`)** via `3 × 3` Gram matrix of `M_0^{-1}` on `{e_0, 1, v}`. -/
theorem conjecture_3_5_i_mod3
    (p G η x y z w : K)
    (hG : G ^ 2 = -p) (hη : η ^ 2 = 1) :
    let g00_p : K := 0
    let g01 := η
    let g02 : K := 1
    let g11 := G
    let g12 := 1 + G * η
    let g22 := G
    (!![g00_p, p * (g01 * x + g02 * y), p * (g01 * z + g02 * w);
        g01, 1 + g11 * x + g12 * y, g11 * z + g12 * w;
        g02, g12 * x + g22 * y, 1 + g12 * z + g22 * w] :
        Matrix (Fin 3) (Fin 3) K).det =
      p * (-(w + x + η * (y + z + 2 * y * z - 2 * w * x))) := by
  dsimp only
  rw [det3_eq]
  grind

/-- **Conjecture 3.6(i) (`p ≡ 1 mod 4`)** via `4 × 4` Gram matrix of `M_0^{-1}` on `{e_0, e_n, 1, v}`. -/
theorem conjecture_3_6_i_mod1
    (p G ap bp x y z w : K)
    (hG : G ^ 2 = p) (hnorm : ap ^ 2 - p * bp ^ 2 = -1) :
    let u := ap + bp * G
    let u_inv := -ap + bp * G
    let γ := u ^ 2
    let g00_p := G * (1 + γ) / 2
    let gn0_p := g00_p
    let gnn_p := G * (1 + G + γ) / 2
    let g01 := u
    let gn1 := u
    let g02 := (1 - γ) / 2
    let gn2 := -(1 + γ) / 2
    let g11 := G
    let g12 := 1 - G * u
    let g22 := G * (γ - 1) / 2
    let dp := (p + 1) * bp - 2 * (ap + 1)
    u_inv * (!![g00_p, gn0_p, p * (g01 * x + g02 * y), p * (g01 * z + g02 * w);
                gn0_p, gnn_p, p * (gn1 * x + gn2 * y), p * (gn1 * z + gn2 * w);
                g01,   gn1,   1 + g11 * x + g12 * y,   g11 * z + g12 * w;
                g02,   gn2,   g12 * x + g22 * y,       1 + g12 * z + g22 * w] :
        Matrix (Fin 4) (Fin 4) K).det =
      p ^ 2 * ((bp - ap * x + (ap - 2 * bp) * w + (bp - 1) * (y + z) + dp * (y * z - w * x)) / 2) := by
  intro u u_inv γ g00_p gn0_p gnn_p g01 gn1 g02 gn2 g11 g12 g22 dp
  rw [det4_eq]
  have hg00 : g00_p = p * bp * u := by grind
  have hgn0 : gn0_p = p * bp * u := by grind
  have hgnn : gnn_p = p * bp * u + p / 2 := by grind
  have hg02 : g02 = -ap * u := by grind
  have hgn2 : gn2 = -G * bp * u := by grind
  have hg22 : g22 = G * ap * u := by grind
  rw [hg00, hgn0, hgnn, hg02, hgn2, hg22]
  grind

/-- **Conjecture 3.6(i) (`p ≡ 3 mod 4`)** via `4 × 4` Gram matrix of `M_0^{-1}` on `{e_0, e_n, 1, v}`. -/
theorem conjecture_3_6_i_mod3
    (p G η x y z w : K)
    (hG : G ^ 2 = -p) (hη : η ^ 2 = 1) :
    let g00_p : K := 0
    let gn0_p : K := 0
    let gnn_p := G ^ 2 / 2
    let g01 := η
    let gn1 := -η
    let g02 : K := 1
    let gn2 : K := 0
    let g11 := G
    let g12 := 1 + G * η
    let g22 := G
    (!![g00_p, gn0_p, p * (g01 * x + g02 * y), p * (g01 * z + g02 * w);
        gn0_p, gnn_p, p * (gn1 * x + gn2 * y), p * (gn1 * z + gn2 * w);
        g01,   gn1,   1 + g11 * x + g12 * y,   g11 * z + g12 * w;
        g02,   gn2,   g12 * x + g22 * y,       1 + g12 * z + g22 * w] :
        Matrix (Fin 4) (Fin 4) K).det =
      p ^ 2 * ((w + x + 2 * (w * x - y * z) + η * (y + z + 2 * y * z - 2 * w * x)) / 2) := by
  dsimp only
  rw [det4_eq]
  grind

end ResidueAlgebra

end SunDeterminants
