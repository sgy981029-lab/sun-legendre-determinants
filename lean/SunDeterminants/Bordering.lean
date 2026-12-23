import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.LinearAlgebra.Matrix.SchurComplement
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FinCases

/-!
# Elementary Linear-Algebraic Reductions (Lemmas 2.1 and 2.2)

This file formalizes, with zero axioms and zero `sorry`s over an arbitrary commutative ring `R`
(or field `K`), the two foundational matrix lemmas of our paper:

1. `rank2_bordering_lemma` (Lemma 2.1): For any matrix `A` with `A e_r = v`, `e_rᵀ A = vᵀ`,
   `ones r = 1`, `v r = 1`, the four-variable rank-two perturbation
   `A + x·11ᵀ + y·v1ᵀ + z·1vᵀ + w·vvᵀ` reduces to
   `c0 * ((1 + y) * (1 + z) + w * (1 - x)) + c1 * ((w + 1) * x - y * z)`,
   where `c0 = det A` and `c1 = det (A + 11ᵀ) - det A`.
2. `gram_minor_formula` (Lemma 2.2): The bordered Schur-complement / Gram-matrix identity
   for perturbed principal minors of an invertible matrix `M`.
-/

open Matrix

namespace SunDeterminants

section Rank2Bordering

variable {R : Type*} [CommRing R]
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Auxiliary 1-bordered determinant: `det [[A, -b•ones], [onesᵀ, a]] = a * det A + b * c1`
where `c1 = det (A + ones·onesᵀ) - det A`. -/
lemma det_fromBlocks_rank1 (A : Matrix ι ι R) (ones : ι → R) (a b : R) :
    (fromBlocks A (Matrix.of fun i (_ : Fin 1) => -(b * ones i))
      (Matrix.of fun (_ : Fin 1) j => ones j)
      (Matrix.of fun (_ : Fin 1) (_ : Fin 1) => a)).det =
      a * A.det + b * ((A + vecMulVec ones ones).det - A.det) := by
  have hschur : ∀ t : R,
      (fromBlocks A (Matrix.of fun i (_ : Fin 1) => -(t * ones i))
        (Matrix.of fun (_ : Fin 1) j => ones j)
        (1 : Matrix (Fin 1) (Fin 1) R)).det =
      (A + t • vecMulVec ones ones).det := by
    intro t
    let : Invertible (1 : Matrix (Fin 1) (Fin 1) R) := invertibleOne
    rw [Matrix.det_fromBlocks₂₂]
    simp only [Matrix.det_one, invOf_one, Matrix.mul_one, one_mul]
    congr 1
    ext i j
    simp [Matrix.mul_apply, Matrix.vecMulVec_apply]
    ring
  let M : R → R → Matrix (ι ⊕ Fin 1) (ι ⊕ Fin 1) R := fun a' b' =>
    fromBlocks A (Matrix.of fun i (_ : Fin 1) => -(b' * ones i))
      (Matrix.of fun (_ : Fin 1) j => ones j)
      (Matrix.of fun (_ : Fin 1) (_ : Fin 1) => a')
  have hsplit_row : ∀ a' b' : R, (M a' b').det = a' * A.det + (M 0 b').det := by
    intro a' b'
    have hrow_eq : M a' b' =
        (M 0 b').updateRow (Sum.inr 0)
          (a' • Pi.single (Sum.inr 0) 1 + M 0 b' (Sum.inr 0)) := by
      ext r c
      cases r with
      | inl i =>
        cases c <;> simp [M, Matrix.updateRow_apply]
      | inr i =>
        fin_cases i
        cases c with
        | inl j => simp [M, Matrix.updateRow_apply, Pi.single_apply]
        | inr j =>
          fin_cases j
          simp [M, Matrix.updateRow_apply, Pi.single_apply]
    rw [hrow_eq, Matrix.det_updateRow_add, Matrix.det_updateRow_smul]
    have hself : (M 0 b').updateRow (Sum.inr 0) (M 0 b' (Sum.inr 0)) = M 0 b' := by
      simp
    rw [hself]
    have htri : ((M 0 b').updateRow (Sum.inr 0) (Pi.single (Sum.inr 0) 1)).det = A.det := by
      have heq : (M 0 b').updateRow (Sum.inr 0) (Pi.single (Sum.inr 0) 1) =
          fromBlocks A (Matrix.of fun i (_ : Fin 1) => -(b' * ones i))
            (0 : Matrix (Fin 1) ι R) (1 : Matrix (Fin 1) (Fin 1) R) := by
        ext r c
        cases r with
        | inl i => cases c <;> simp [M, Matrix.updateRow_apply]
        | inr i =>
          fin_cases i
          cases c with
          | inl j => simp [M, Matrix.updateRow_apply, Pi.single_apply]
          | inr j => fin_cases j; simp [M, Matrix.updateRow_apply, Pi.single_apply]
      rw [heq, Matrix.det_fromBlocks_zero₂₁, Matrix.det_one, mul_one]
    rw [htri]
  have hscale_col : (M 0 b).det = b * (M 0 1).det := by
    have hcol_eq : M 0 b = (M 0 1).updateCol (Sum.inr 0) (b • fun r => M 0 1 r (Sum.inr 0)) := by
      ext r c
      cases c with
      | inl j => cases r <;> simp [M, Matrix.updateCol_apply]
      | inr j =>
        fin_cases j
        cases r with
        | inl i => simp [M, Matrix.updateCol_apply]
        | inr i => fin_cases i; simp [M, Matrix.updateCol_apply]
    rw [hcol_eq, Matrix.det_updateCol_smul]
    have hself : (M 0 1).updateCol (Sum.inr 0) (fun r => M 0 1 r (Sum.inr 0)) = M 0 1 := by
      simp
    rw [hself]
  have hM11 : (M 1 1).det = (A + vecMulVec ones ones).det := by
    have h1 : M 1 1 = fromBlocks A (Matrix.of fun i (_ : Fin 1) => -((1 : R) * ones i))
        (Matrix.of fun (_ : Fin 1) j => ones j) (1 : Matrix (Fin 1) (Fin 1) R) := by
      ext r c
      cases r with
      | inl i => cases c <;> simp [M]
      | inr i =>
        fin_cases i
        cases c with
        | inl j => simp [M]
        | inr j => fin_cases j; simp [M]
    rw [h1, hschur 1, one_smul]
  have hM01 : (M 0 1).det = (A + vecMulVec ones ones).det - A.det := by
    have := hsplit_row 1 1
    rw [hM11, one_mul] at this
    linear_combination -this
  calc
    (M a b).det = a * A.det + (M 0 b).det := hsplit_row a b
    _ = a * A.det + b * (M 0 1).det := by rw [hscale_col]
    _ = a * A.det + b * ((A + vecMulVec ones ones).det - A.det) := by rw [hM01]

/-- **Lemma 2.1 (Rank-Two Bordering Lemma).**
Over any commutative ring `R`, if `A` has `r`-th column `v` and `r`-th row `vᵀ` with
`ones r = 1` and `v r = 1`, then the four-variable perturbation
`A + x·11ᵀ + y·v1ᵀ + z·1vᵀ + w·vvᵀ` has determinant
`c0 * ((1 + y) * (1 + z) + w * (1 - x)) + c1 * ((w + 1) * x - y * z)`,
where `c0 = det A` and `c1 = det (A + 11ᵀ) - det A`. -/
theorem rank2_bordering_lemma
    (A : Matrix ι ι R) (ones v : ι → R) (r : ι)
    (hcol : ∀ j, A j r = v j) (hrow : ∀ k, A r k = v k)
    (h1 : ones r = 1) (hv : v r = 1) (x y z w : R) :
    (A + x • vecMulVec ones ones + y • vecMulVec v ones +
        z • vecMulVec ones v + w • vecMulVec v v).det =
      A.det * ((1 + y) * (1 + z) + w * (1 - x)) +
      ((A + vecMulVec ones ones).det - A.det) * ((w + 1) * x - y * z) := by
  let B0 : Matrix ι (Fin 2) R :=
    Matrix.of fun i c => if c = 0 then -(x * ones i + y * v i) else -(z * ones i + w * v i)
  let C0 : Matrix (Fin 2) ι R :=
    Matrix.of fun a j => if a = 0 then ones j else v j
  let N0 : Matrix (ι ⊕ Fin 2) (ι ⊕ Fin 2) R := fromBlocks A B0 C0 1
  have hN0 : N0.det =
      (A + x • vecMulVec ones ones + y • vecMulVec v ones +
        z • vecMulVec ones v + w • vecMulVec v v).det := by
    let : Invertible (1 : Matrix (Fin 2) (Fin 2) R) := invertibleOne
    rw [Matrix.det_fromBlocks₂₂]
    simp only [Matrix.det_one, invOf_one, Matrix.mul_one, one_mul]
    congr 1
    ext i j
    simp [B0, C0, Matrix.mul_apply, Fin.sum_univ_two, Matrix.vecMulVec_apply]
    ring
  let N1 := N0.updateCol (Sum.inr 0) (fun i => N0 i (Sum.inr 0) + y * N0 i (Sum.inl r))
  have hdet1 : N1.det = N0.det := by
    have hne : (Sum.inr (0 : Fin 2) : ι ⊕ Fin 2) ≠ Sum.inl r := by simp
    simpa [N1, add_comm] using Matrix.det_updateCol_add_smul_self N0 hne y
  let N2 := N1.updateCol (Sum.inr 1) (fun i => N1 i (Sum.inr 1) + w * N1 i (Sum.inl r))
  have hdet2 : N2.det = N1.det := by
    have hne : (Sum.inr (1 : Fin 2) : ι ⊕ Fin 2) ≠ Sum.inl r := by simp
    simpa [N2, add_comm] using Matrix.det_updateCol_add_smul_self N1 hne w
  let N3 := N2.updateRow (Sum.inr 1) (N2 (Sum.inr 1) + (-1 : R) • N2 (Sum.inl r))
  have hdet3 : N3.det = N2.det := by
    have hne : (Sum.inr (1 : Fin 2) : ι ⊕ Fin 2) ≠ Sum.inl r := by simp
    exact Matrix.det_updateRow_add_smul_self N2 hne (-1)
  have hN3_inl_inl : ∀ i j, N3 (Sum.inl i) (Sum.inl j) = A i j := by
    intro i j; simp [N3, N2, N1, N0]
  have hN3_inl_0 : ∀ i, N3 (Sum.inl i) (Sum.inr 0) = -(x * ones i) := by
    intro i; simp [N3, N2, N1, N0, B0, hcol i]
  have hN3_inl_1 : ∀ i, N3 (Sum.inl i) (Sum.inr 1) = -(z * ones i) := by
    intro i; simp [N3, N2, N1, N0, B0, hcol i]
  have hN3_0_inl : ∀ j, N3 (Sum.inr 0) (Sum.inl j) = ones j := by
    intro j; simp [N3, N2, N1, N0, C0]
  have hN3_0_0 : N3 (Sum.inr 0) (Sum.inr 0) = 1 + y := by
    simp [N3, N2, N1, N0, C0, h1]
  have hN3_0_1 : N3 (Sum.inr 0) (Sum.inr 1) = w := by
    simp [N3, N2, N1, N0, C0, h1]
  have hN3_1_inl : ∀ j, N3 (Sum.inr 1) (Sum.inl j) = 0 := by
    intro j; simp [N3, N2, N1, N0, C0, hrow j]
  have hN3_1_0 : N3 (Sum.inr 1) (Sum.inr 0) = x + y := by
    simp [N3, N2, N1, N0, B0, C0, hcol r, h1, hv]; ring
  have hN3_1_1 : N3 (Sum.inr 1) (Sum.inr 1) = 1 + w + z := by
    simp [N3, N2, N1, N0, B0, C0, hcol r, h1, hv]
  have hlast : N3 =
      N3.updateRow (Sum.inr 1)
        ((x + y) • Pi.single (Sum.inr 0) 1 + (1 + w + z) • Pi.single (Sum.inr 1) 1) := by
    ext a b
    by_cases ha : a = Sum.inr 1
    · subst ha
      cases b with
      | inl j => simp [Matrix.updateRow_apply, Pi.single_apply, hN3_1_inl j]
      | inr j =>
        fin_cases j
        · simp [Matrix.updateRow_apply, Pi.single_apply, hN3_1_0]
        · simp [Matrix.updateRow_apply, Pi.single_apply, hN3_1_1]
    · simp [Matrix.updateRow_apply, ha]
  let e : (ι ⊕ Fin 1) ⊕ Fin 1 ≃ ι ⊕ Fin 2 :=
    { toFun := fun s => match s with
        | Sum.inl (Sum.inl i) => Sum.inl i
        | Sum.inl (Sum.inr _) => Sum.inr 0
        | Sum.inr _ => Sum.inr 1
      invFun := fun s => match s with
        | Sum.inl i => Sum.inl (Sum.inl i)
        | Sum.inr 0 => Sum.inl (Sum.inr 0)
        | Sum.inr 1 => Sum.inr 0
      left_inv := by
        rintro ((i | i) | i)
        · rfl
        · fin_cases i; rfl
        · fin_cases i; rfl
      right_inv := by
        rintro (i | j)
        · rfl
        · fin_cases j <;> rfl }
  have hcof1 : (N3.updateRow (Sum.inr 1) (Pi.single (Sum.inr 1) 1)).det =
      (1 + y) * A.det + x * ((A + vecMulVec ones ones).det - A.det) := by
    rw [← Matrix.det_reindex_self e.symm]
    have hre : Matrix.reindex e.symm e.symm (N3.updateRow (Sum.inr 1) (Pi.single (Sum.inr 1) 1)) =
        fromBlocks
          (fromBlocks A (Matrix.of fun i (_ : Fin 1) => -(x * ones i))
            (Matrix.of fun (_ : Fin 1) j => ones j)
            (Matrix.of fun (_ : Fin 1) (_ : Fin 1) => 1 + y))
          (Matrix.of fun a (_ : Fin 1) => match a with
            | Sum.inl i => -(z * ones i)
            | Sum.inr _ => w)
          0 1 := by
      ext a b
      rcases a with (i | i) | i <;> rcases b with (j | j) | j
      · simp [e, Matrix.updateRow_apply, hN3_inl_inl]
      · fin_cases j; simp [e, Matrix.updateRow_apply, hN3_inl_0]
      · fin_cases j; simp [e, Matrix.updateRow_apply, hN3_inl_1]
      · fin_cases i; simp [e, Matrix.updateRow_apply, hN3_0_inl]
      · fin_cases i; fin_cases j; simp [e, Matrix.updateRow_apply, hN3_0_0]
      · fin_cases i; fin_cases j; simp [e, Matrix.updateRow_apply, hN3_0_1]
      · fin_cases i; simp [e, Matrix.updateRow_apply, Pi.single_apply]
      · fin_cases i; fin_cases j; simp [e, Matrix.updateRow_apply, Pi.single_apply]
      · fin_cases i; fin_cases j; simp [e, Matrix.updateRow_apply, Pi.single_apply]
    rw [hre, Matrix.det_fromBlocks_zero₂₁, Matrix.det_one, mul_one, det_fromBlocks_rank1]
  have hcof0 : (N3.updateRow (Sum.inr 1) (Pi.single (Sum.inr 0) 1)).det =
      -(w * A.det + z * ((A + vecMulVec ones ones).det - A.det)) := by
    let Q := N3.updateRow (Sum.inr 1) (Pi.single (Sum.inr 0) 1)
    let sw : Equiv.Perm (ι ⊕ Fin 2) := Equiv.swap (Sum.inr 0) (Sum.inr 1)
    have hsw_det : (Q.submatrix id sw).det = -Q.det := by
      have h1' : (Q.submatrix id sw).det = ((Q.submatrix id sw)ᵀ).det := (Matrix.det_transpose _).symm
      rw [h1']
      have h2' : (Q.submatrix id sw)ᵀ = Qᵀ.submatrix sw id := by ext a b; rfl
      rw [h2', Matrix.det_permute, Equiv.Perm.sign_swap (by simp)]
      simp [Matrix.det_transpose]
    have hsw_eval : (Q.submatrix id sw).det =
        w * A.det + z * ((A + vecMulVec ones ones).det - A.det) := by
      rw [← Matrix.det_reindex_self e.symm]
      have hre : Matrix.reindex e.symm e.symm (Q.submatrix id sw) =
          fromBlocks
            (fromBlocks A (Matrix.of fun i (_ : Fin 1) => -(z * ones i))
              (Matrix.of fun (_ : Fin 1) j => ones j)
              (Matrix.of fun (_ : Fin 1) (_ : Fin 1) => w))
            (Matrix.of fun a (_ : Fin 1) => match a with
              | Sum.inl i => -(x * ones i)
              | Sum.inr _ => 1 + y)
            0 1 := by
        have hsw_inl : ∀ j : ι, sw (Sum.inl j) = Sum.inl j := by
          intro j; exact Equiv.swap_apply_of_ne_of_ne (by simp) (by simp)
        ext a b
        rcases a with (i | i) | i <;> rcases b with (j | j) | j
        · simp [Q, e, hsw_inl, Matrix.updateRow_apply, hN3_inl_inl]
        · fin_cases j; simp [Q, sw, e, Matrix.updateRow_apply, hN3_inl_1]
        · fin_cases j; simp [Q, sw, e, Matrix.updateRow_apply, hN3_inl_0]
        · fin_cases i; simp [Q, e, hsw_inl, Matrix.updateRow_apply, hN3_0_inl]
        · fin_cases i; fin_cases j; simp [Q, sw, e, Matrix.updateRow_apply, hN3_0_1]
        · fin_cases i; fin_cases j; simp [Q, sw, e, Matrix.updateRow_apply, hN3_0_0]
        · fin_cases i; simp [Q, e, hsw_inl, Matrix.updateRow_apply]
        · fin_cases i; fin_cases j; simp [Q, sw, e, Matrix.updateRow_apply]
        · fin_cases i; fin_cases j; simp [Q, sw, e, Matrix.updateRow_apply]
      rw [hre, Matrix.det_fromBlocks_zero₂₁, Matrix.det_one, mul_one, det_fromBlocks_rank1]
    change Q.det = _
    linear_combination hsw_det - hsw_eval
  rw [← hN0, ← hdet1, ← hdet2, ← hdet3]
  conv_lhs => rw [hlast]
  rw [Matrix.det_updateRow_add, Matrix.det_updateRow_smul, Matrix.det_updateRow_smul,
    hcof0, hcof1]
  ring

end Rank2Bordering

section GramMinor

variable {K : Type*} [Field K]
variable {ι κ τ : Type*} [Fintype ι] [Fintype κ] [Fintype τ]
variable [DecidableEq ι] [DecidableEq κ] [DecidableEq τ]

/-- **Lemma 2.2 (Bordered Schur-Complement / Gram-Matrix Formula).**
For any invertible matrix `M : Matrix ι ι K`, `E : Matrix ι κ K`, `U : Matrix ι τ K`,
and `P : Matrix τ τ K`, the bordered minor matrix `fromBlocks (M + U*P*Uᵀ) (-E) Eᵀ 0`
equals `det M` times the Gram-matrix determinant
`det [[Eᵀ M⁻¹ E, Eᵀ M⁻¹ U P], [Uᵀ M⁻¹ E, 1 + Uᵀ M⁻¹ U P]]`. -/
theorem gram_minor_formula
    (M : Matrix ι ι K) (hM : IsUnit M.det)
    (E : Matrix ι κ K) (U : Matrix ι τ K) (P : Matrix τ τ K) :
    (fromBlocks (M + U * P * Uᵀ) (-E) Eᵀ (0 : Matrix κ κ K)).det =
      M.det *
        (fromBlocks (Eᵀ * M⁻¹ * E) (Eᵀ * M⁻¹ * U * P)
          (Uᵀ * M⁻¹ * E) (1 + Uᵀ * M⁻¹ * U * P)).det := by
  -- Consider the 3-block matrix `W` indexed by `ι ⊕ (κ ⊕ τ)` with top-left block `M`:
  let B : Matrix ι (κ ⊕ τ) K := Matrix.of fun i c => match c with
    | Sum.inl k => -E i k
    | Sum.inr t => -(U * P) i t
  let C : Matrix (κ ⊕ τ) ι K := Matrix.of fun r j => match r with
    | Sum.inl k => Eᵀ k j
    | Sum.inr t => Uᵀ t j
  let D : Matrix (κ ⊕ τ) (κ ⊕ τ) K := fromBlocks 0 0 0 (1 : Matrix τ τ K)
  let W : Matrix (ι ⊕ (κ ⊕ τ)) (ι ⊕ (κ ⊕ τ)) K := fromBlocks M B C D
  -- Evaluation 1: Schur complement of `M` via `det_fromBlocks₁₁`.
  have h1 : W.det = M.det *
      (fromBlocks (Eᵀ * M⁻¹ * E) (Eᵀ * M⁻¹ * U * P)
        (Uᵀ * M⁻¹ * E) (1 + Uᵀ * M⁻¹ * U * P)).det := by
    have : Invertible M := Matrix.invertibleOfIsUnitDet M hM
    rw [Matrix.det_fromBlocks₁₁]
    congr 1
    have hinv : (⅟M : Matrix ι ι K) = M⁻¹ := by
      rw [Matrix.invOf_eq_nonsing_inv]
    rw [hinv]
    congr 1
    ext r c
    rcases r with k | t <;> rcases c with k' | t'
    · simp [D, C, B, Matrix.mul_apply, Matrix.mul_assoc]
    · simp [D, C, B, Matrix.mul_apply, Matrix.mul_assoc]
    · simp [D, C, B, Matrix.mul_apply, Matrix.mul_assoc]
    · simp [D, C, B, Matrix.mul_apply, Matrix.mul_assoc]
  -- Evaluation 2: Reassociate `(ι ⊕ (κ ⊕ τ)) ≃ (ι ⊕ κ) ⊕ τ` and take Schur complement of `1 : Matrix τ τ K`.
  let e : (ι ⊕ κ) ⊕ τ ≃ ι ⊕ (κ ⊕ τ) := Equiv.sumAssoc ι κ τ
  have h2 : W.det = (fromBlocks (M + U * P * Uᵀ) (-E) Eᵀ (0 : Matrix κ κ K)).det := by
    rw [← Matrix.det_reindex_self e.symm]
    let B' : Matrix (ι ⊕ κ) τ K := Matrix.of fun r t => match r with
      | Sum.inl i => -(U * P) i t
      | Sum.inr _ => 0
    let C' : Matrix τ (ι ⊕ κ) K := Matrix.of fun t c => match c with
      | Sum.inl j => Uᵀ t j
      | Sum.inr _ => 0
    have hre : Matrix.reindex e.symm e.symm W =
        fromBlocks (fromBlocks M (-E) Eᵀ 0) B' C' (1 : Matrix τ τ K) := by
      ext r c
      rcases r with (i | k) | t <;> rcases c with (j | k') | t' <;>
        simp [W, B, C, D, B', C', e]
    let : Invertible (1 : Matrix τ τ K) := invertibleOne
    rw [hre, Matrix.det_fromBlocks₂₂]
    simp only [Matrix.det_one, invOf_one, Matrix.mul_one, one_mul]
    congr 1
    ext r c
    rcases r with i | k <;> rcases c with j | k'
    · simp [B', C', Matrix.mul_apply]
    · simp [B', C', Matrix.mul_apply]
    · simp [B', C', Matrix.mul_apply]
    · simp [B', C', Matrix.mul_apply]
  rw [← h2, h1]

end GramMinor

end SunDeterminants
