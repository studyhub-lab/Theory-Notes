import SymmetricModulusNorms.ModulusDefs

/-!
# Theorem 3 & Propositions 3.1 / 4.2: Sharp Quadratic Characterization at `p = 2`, Direct-Sum Zero-Padding Lifting, and Universal Diagonal Schatten Validity
-/

noncomputable section

set_option linter.unusedSimpArgs false

open scoped BigOperators

namespace SymmetricModulusNorms

def symModSq {n : ℕ} (X : Matrix (Fin n) (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  (1 / 2 : ℝ) • (X.transpose * X + X * X.transpose)

def blockEmbed {n : ℕ} (X : Matrix (Fin n) (Fin n) ℝ) :
    Matrix (Fin n ⊕ Fin n) (Fin n) ℝ :=
  Matrix.of fun r j =>
    match r with
    | Sum.inl i => (1 / Real.sqrt 2) * X i j
    | Sum.inr i => (1 / Real.sqrt 2) * X.transpose i j

def squareBlockEmbed {n : ℕ} (X : Matrix (Fin n) (Fin n) ℝ) :
    Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ :=
  Matrix.of fun r c =>
    match c with
    | Sum.inl j => blockEmbed X r j
    | Sum.inr _ => 0

def padSquare2n {n : ℕ} (P : Matrix (Fin n) (Fin n) ℝ) :
    Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ :=
  Matrix.of fun r c =>
    match r, c with
    | Sum.inl i, Sum.inl j => P i j
    | _, _ => 0

def IsOrthogonalMat {m : Type*} [Fintype m] [DecidableEq m] (U : Matrix m m ℝ) : Prop :=
  U.transpose * U = 1 ∧ U * U.transpose = 1

def blockDiag2n {n : ℕ} (A B : Matrix (Fin n) (Fin n) ℝ) :
    Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ :=
  Matrix.of fun r c =>
    match r, c with
    | Sum.inl i, Sum.inl j => A i j
    | Sum.inr i, Sum.inr j => B i j
    | _, _ => 0

theorem blockEmbed_add {n : ℕ} (A B : Matrix (Fin n) (Fin n) ℝ) :
    blockEmbed (A + B) = blockEmbed A + blockEmbed B := by
  ext r j
  cases r <;> simp [blockEmbed, Matrix.add_apply, Matrix.transpose_apply, mul_add]

theorem blockEmbed_smul {n : ℕ} (c : ℝ) (X : Matrix (Fin n) (Fin n) ℝ) :
    blockEmbed (c • X) = c • blockEmbed X := by
  ext r j
  cases r <;> simp [blockEmbed, Matrix.smul_apply, Matrix.transpose_apply, smul_eq_mul] <;> ring

theorem squareBlockEmbed_add {n : ℕ} (A B : Matrix (Fin n) (Fin n) ℝ) :
    squareBlockEmbed (A + B) = squareBlockEmbed A + squareBlockEmbed B := by
  ext r c
  cases c <;> simp [squareBlockEmbed, blockEmbed_add, Matrix.add_apply]

theorem squareBlockEmbed_smul {n : ℕ} (c : ℝ) (X : Matrix (Fin n) (Fin n) ℝ) :
    squareBlockEmbed (c • X) = c • squareBlockEmbed X := by
  ext r col
  cases col <;> simp [squareBlockEmbed, blockEmbed_smul, Matrix.smul_apply]

theorem blockEmbed_gram_eq_symModSq {n : ℕ} (X : Matrix (Fin n) (Fin n) ℝ) :
    (blockEmbed X).transpose * blockEmbed X = symModSq X := by
  have hsqrt2 : (1 / Real.sqrt 2) * (1 / Real.sqrt 2) = (1 / 2 : ℝ) := by
    rw [div_mul_div_comm, one_mul, Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
  ext i j
  simp only [Matrix.mul_apply, Matrix.transpose_apply, Fintype.sum_sum_type,
    blockEmbed, Matrix.of_apply, symModSq, Matrix.smul_apply, Matrix.add_apply, smul_eq_mul]
  have hl :
      (∑ x : Fin n, (1 / Real.sqrt 2 * X x i) * (1 / Real.sqrt 2 * X x j)) =
      (1 / 2 : ℝ) * ∑ x : Fin n, X x i * X x j := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun x _ => ?_
    calc (1 / Real.sqrt 2 * X x i) * (1 / Real.sqrt 2 * X x j)
        = ((1 / Real.sqrt 2) * (1 / Real.sqrt 2)) * (X x i * X x j) := by ring
      _ = (1 / 2 : ℝ) * (X x i * X x j) := by rw [hsqrt2]
  have hr :
      (∑ x : Fin n, (1 / Real.sqrt 2 * X i x) * (1 / Real.sqrt 2 * X j x)) =
      (1 / 2 : ℝ) * ∑ x : Fin n, X i x * X j x := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun x _ => ?_
    calc (1 / Real.sqrt 2 * X i x) * (1 / Real.sqrt 2 * X j x)
        = ((1 / Real.sqrt 2) * (1 / Real.sqrt 2)) * (X i x * X j x) := by ring
      _ = (1 / 2 : ℝ) * (X i x * X j x) := by rw [hsqrt2]
  rw [hl, hr]
  ring

theorem squareBlockEmbed_gram {n : ℕ} (X : Matrix (Fin n) (Fin n) ℝ) :
    (squareBlockEmbed X).transpose * squareBlockEmbed X = padSquare2n (symModSq X) := by
  ext r c
  cases r with
  | inl i =>
    cases c with
    | inl j =>
      have h := congr_arg (fun M => M i j) (blockEmbed_gram_eq_symModSq X)
      simpa [squareBlockEmbed, padSquare2n, Matrix.mul_apply, Matrix.transpose_apply] using h
    | inr j =>
      simp [squareBlockEmbed, padSquare2n, Matrix.mul_apply, Matrix.transpose_apply]
  | inr i =>
    cases c <;> simp [squareBlockEmbed, padSquare2n, Matrix.mul_apply, Matrix.transpose_apply]

theorem squareBlockEmbed_gram_eq_padSquare2n_gram {n : ℕ}
    (X Q : Matrix (Fin n) (Fin n) ℝ) (hSym : Q.transpose = Q) (hSq : Q * Q = symModSq X) :
    (squareBlockEmbed X).transpose * squareBlockEmbed X =
      (padSquare2n Q).transpose * padSquare2n Q := by
  rw [squareBlockEmbed_gram, ← hSq]
  ext r c
  cases r with
  | inl i =>
    cases c with
    | inl j =>
      simp only [padSquare2n, Matrix.mul_apply, Matrix.transpose_apply, Matrix.of_apply,
        Fintype.sum_sum_type, mul_zero, Finset.sum_const_zero, add_zero]
      refine Finset.sum_congr rfl fun k _ => ?_
      have hk : Q k i = Q i k := by
        have := congr_arg (fun M => M i k) hSym
        simpa [Matrix.transpose_apply] using this
      rw [hk]
    | inr j =>
      simp [padSquare2n, Matrix.mul_apply, Matrix.transpose_apply, Fintype.sum_sum_type]
  | inr i =>
    cases c <;> simp [padSquare2n, Matrix.mul_apply, Matrix.transpose_apply, Fintype.sum_sum_type]

theorem blockDiag2n_mul {n : ℕ} (A₁ B₁ A₂ B₂ : Matrix (Fin n) (Fin n) ℝ) :
    blockDiag2n A₁ B₁ * blockDiag2n A₂ B₂ = blockDiag2n (A₁ * A₂) (B₁ * B₂) := by
  ext r c
  cases r <;> cases c <;>
    simp [blockDiag2n, Matrix.mul_apply, Fintype.sum_sum_type]

theorem blockDiag2n_transpose {n : ℕ} (A B : Matrix (Fin n) (Fin n) ℝ) :
    (blockDiag2n A B).transpose = blockDiag2n A.transpose B.transpose := by
  ext r c
  cases r <;> cases c <;> simp [blockDiag2n, Matrix.transpose_apply]

theorem blockDiag2n_one {n : ℕ} :
    blockDiag2n (1 : Matrix (Fin n) (Fin n) ℝ) (1 : Matrix (Fin n) (Fin n) ℝ) = 1 := by
  ext r c
  cases r <;> cases c <;> simp [blockDiag2n, Matrix.one_apply]

theorem blockDiag2n_isOrthogonal {n : ℕ} {A B : Matrix (Fin n) (Fin n) ℝ}
    (hA : IsOrthogonalMat A) (hB : IsOrthogonalMat B) :
    IsOrthogonalMat (blockDiag2n A B) := by
  refine ⟨?_, ?_⟩
  · rw [blockDiag2n_transpose, blockDiag2n_mul, hA.1, hB.1, blockDiag2n_one]
  · rw [blockDiag2n_transpose, blockDiag2n_mul, hA.2, hB.2, blockDiag2n_one]

theorem squareBlockEmbed_orth_conj {n : ℕ} (X U : Matrix (Fin n) (Fin n) ℝ) :
    squareBlockEmbed (U * X * U.transpose) =
      blockDiag2n U U * squareBlockEmbed X * blockDiag2n U.transpose 1 := by
  have hT : (U * X * U.transpose).transpose = U * X.transpose * U.transpose := by
    simp [Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.mul_assoc]
  ext r c
  cases r with
  | inl i =>
    cases c with
    | inl j =>
      simp only [squareBlockEmbed, blockEmbed, blockDiag2n, Matrix.mul_apply,
        Matrix.transpose_apply, Matrix.of_apply, Fintype.sum_sum_type, zero_mul, mul_zero,
        Finset.sum_const_zero, add_zero, zero_add]
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun l _ => ?_
      simp only [Finset.sum_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ => by ring
    | inr j =>
      simp [squareBlockEmbed, blockDiag2n, Matrix.mul_apply, Fintype.sum_sum_type]
  | inr i =>
    cases c with
    | inl j =>
      simp only [squareBlockEmbed, blockEmbed, Matrix.of_apply]
      rw [hT]
      simp only [blockDiag2n, Matrix.mul_apply, Matrix.transpose_apply, Matrix.of_apply,
        Fintype.sum_sum_type, zero_mul, mul_zero, Finset.sum_const_zero, add_zero, zero_add]
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun l _ => ?_
      simp only [Finset.sum_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ => by ring
    | inr j =>
      simp [squareBlockEmbed, blockDiag2n, Matrix.mul_apply, Fintype.sum_sum_type]

theorem symModSq_eq_zero_iff {n : ℕ} (X : Matrix (Fin n) (Fin n) ℝ) :
    symModSq X = 0 ↔ X = 0 := by
  constructor
  · intro h0
    ext i j
    have hdiag := congr_arg (fun M => M j j) h0
    simp only [symModSq, Matrix.smul_apply, Matrix.add_apply, Matrix.mul_apply,
      Matrix.transpose_apply, Matrix.zero_apply, smul_eq_mul] at hdiag
    have hsum_zero : (∑ k : Fin n, X k j * X k j) + (∑ k : Fin n, X j k * X j k) = 0 := by
      linarith
    have h1_nn : 0 ≤ ∑ k : Fin n, X k j * X k j :=
      Finset.sum_nonneg fun k _ => mul_self_nonneg (X k j)
    have h2_nn : 0 ≤ ∑ k : Fin n, X j k * X j k :=
      Finset.sum_nonneg fun k _ => mul_self_nonneg (X j k)
    have hcol_zero : ∑ k : Fin n, X k j * X k j = 0 := by linarith
    have hterm_le : X i j * X i j ≤ ∑ k : Fin n, X k j * X k j :=
      Finset.single_le_sum (fun k _ => mul_self_nonneg (X k j)) (Finset.mem_univ i)
    have hsq0 : X i j * X i j = 0 := le_antisymm (by linarith) (mul_self_nonneg (X i j))
    exact mul_self_eq_zero.mp hsq0
  · rintro rfl
    ext i j
    simp [symModSq]

theorem symModSq_orth_conj {n : ℕ} (X U : Matrix (Fin n) (Fin n) ℝ)
    (hUTU : U.transpose * U = 1) (hUUT : U * U.transpose = 1) :
    symModSq (U * X * U.transpose) = U * symModSq X * U.transpose := by
  have _ := hUUT
  unfold symModSq
  have hT : (U * X * U.transpose).transpose = U * X.transpose * U.transpose := by
    simp [Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.mul_assoc]
  rw [hT]
  have h1 : (U * X.transpose * U.transpose) * (U * X * U.transpose) =
      U * (X.transpose * X) * U.transpose := by
    calc (U * X.transpose * U.transpose) * (U * X * U.transpose)
        = U * X.transpose * (U.transpose * U) * X * U.transpose := by simp [Matrix.mul_assoc]
      _ = U * (X.transpose * X) * U.transpose := by rw [hUTU]; simp [Matrix.mul_assoc]
  have h2 : (U * X * U.transpose) * (U * X.transpose * U.transpose) =
      U * (X * X.transpose) * U.transpose := by
    calc (U * X * U.transpose) * (U * X.transpose * U.transpose)
        = U * X * (U.transpose * U) * X.transpose * U.transpose := by simp [Matrix.mul_assoc]
      _ = U * (X * X.transpose) * U.transpose := by rw [hUTU]; simp [Matrix.mul_assoc]
  rw [h1, h2]
  simp [mul_add, add_mul, smul_mul_assoc, mul_smul_comm, Matrix.mul_assoc]

theorem quadratic_pullback_norm_axioms {n : ℕ}
    (N : Matrix (Fin n ⊕ Fin n) (Fin n) ℝ → ℝ)
    (F : Matrix (Fin n) (Fin n) ℝ → ℝ)
    (hFactor : ∀ M, N M = F (M.transpose * M))
    (hNonneg : ∀ M, 0 ≤ N M)
    (hZero : ∀ M, N M = 0 ↔ M = 0)
    (hHom : ∀ (c : ℝ) M, N (c • M) = |c| * N M)
    (hSubadd : ∀ M₁ M₂, N (M₁ + M₂) ≤ N M₁ + N M₂) :
    (∀ X, 0 ≤ F (symModSq X)) ∧
    (∀ X, F (symModSq X) = 0 ↔ X = 0) ∧
    (∀ (c : ℝ) X, F (symModSq (c • X)) = |c| * F (symModSq X)) ∧
    (∀ A B, F (symModSq (A + B)) ≤ F (symModSq A) + F (symModSq B)) := by
  have hBridge : ∀ X, F (symModSq X) = N (blockEmbed X) := by
    intro X; rw [← blockEmbed_gram_eq_symModSq X, ← hFactor]
  refine ⟨fun X => ?_, fun X => ?_, fun c X => ?_, fun A B => ?_⟩
  · rw [hBridge X]; exact hNonneg _
  · rw [hBridge X, hZero]
    constructor
    · intro hB0
      have hG0 : (blockEmbed X).transpose * blockEmbed X = 0 := by simp [hB0]
      rw [blockEmbed_gram_eq_symModSq] at hG0
      exact (symModSq_eq_zero_iff X).mp hG0
    · rintro rfl
      ext r j; cases r <;> simp [blockEmbed]
  · rw [hBridge (c • X), hBridge X, blockEmbed_smul, hHom]
  · rw [hBridge (A + B), hBridge A, hBridge B, blockEmbed_add]
    exact hSubadd _ _

theorem symmetric_norm_square_extension_p2_theorem {n : ℕ}
    (N2n : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ → ℝ)
    (Mod2 : Matrix (Fin n) (Fin n) ℝ → Matrix (Fin n) (Fin n) ℝ)
    (hModSym : ∀ X, (Mod2 X).transpose = Mod2 X)
    (hModSq : ∀ X, Mod2 X * Mod2 X = symModSq X)
    (hNonneg : ∀ M, 0 ≤ N2n M)
    (hZero : ∀ M, N2n M = 0 ↔ M = 0)
    (hHom : ∀ (c : ℝ) M, N2n (c • M) = |c| * N2n M)
    (hSubadd : ∀ M₁ M₂, N2n (M₁ + M₂) ≤ N2n M₁ + N2n M₂)
    (hBiOrth : ∀ U V M, IsOrthogonalMat U → IsOrthogonalMat V → N2n (U * M * V) = N2n M)
    (hGramInv : ∀ M₁ M₂, M₁.transpose * M₁ = M₂.transpose * M₂ → N2n M₁ = N2n M₂) :
    let Φ : Matrix (Fin n) (Fin n) ℝ → ℝ := fun X => N2n (padSquare2n (Mod2 X))
    (∀ X, Φ X = N2n (squareBlockEmbed X)) ∧
    (∀ X, 0 ≤ Φ X) ∧
    (∀ X, Φ X = 0 ↔ X = 0) ∧
    (∀ (c : ℝ) X, Φ (c • X) = |c| * Φ X) ∧
    (∀ A B, Φ (A + B) ≤ Φ A + Φ B) ∧
    (∀ U X, IsOrthogonalMat U → Φ (U * X * U.transpose) = Φ X) := by
  dsimp only
  have hEq : ∀ X, N2n (padSquare2n (Mod2 X)) = N2n (squareBlockEmbed X) := fun X =>
    (hGramInv (squareBlockEmbed X) (padSquare2n (Mod2 X))
      (squareBlockEmbed_gram_eq_padSquare2n_gram X (Mod2 X) (hModSym X) (hModSq X))).symm
  refine ⟨hEq, fun X => ?_, fun X => ?_, fun c X => ?_, fun A B => ?_, fun U X hU => ?_⟩
  · rw [hEq X]; exact hNonneg _
  · rw [hEq X, hZero]
    constructor
    · intro h0
      have hG0 : (squareBlockEmbed X).transpose * squareBlockEmbed X = 0 := by simp [h0]
      rw [squareBlockEmbed_gram] at hG0
      have hSq0 : symModSq X = 0 := by
        ext i j
        have := congr_arg (fun M => M (Sum.inl i) (Sum.inl j)) hG0
        simpa [padSquare2n] using this
      exact (symModSq_eq_zero_iff X).mp hSq0
    · rintro rfl
      ext r c; cases c <;> cases r <;> simp [squareBlockEmbed, blockEmbed]
  · rw [hEq (c • X), hEq X, squareBlockEmbed_smul, hHom]
  · rw [hEq (A + B), hEq A, hEq B, squareBlockEmbed_add]; exact hSubadd _ _
  · rw [hEq (U * X * U.transpose), hEq X, squareBlockEmbed_orth_conj]
    have hUT : IsOrthogonalMat U.transpose := by
      refine ⟨?_, ?_⟩
      · simpa [Matrix.transpose_transpose] using hU.2
      · simpa [Matrix.transpose_transpose] using hU.1
    have hOne : IsOrthogonalMat (1 : Matrix (Fin n) (Fin n) ℝ) := ⟨by simp, by simp⟩
    exact hBiOrth (blockDiag2n U U) (blockDiag2n U.transpose 1) (squareBlockEmbed X)
      (blockDiag2n_isOrthogonal hU hU) (blockDiag2n_isOrthogonal hUT hOne)

/-- Scalar multiplication commutes with direct-sum zero-padding `padMat2 r`. -/
theorem padMat2_smul (r : ℕ) (c : ℝ) (X : Mat2) :
    padMat2 r (c • X) = c • padMat2 r X := by
  ext i j
  unfold padMat2
  simp only [Matrix.of_apply, Matrix.smul_apply, smul_eq_mul]
  split_ifs <;> ring

/-- **Proposition 3.1 (Direct-Sum Zero-Padding Multiplicativity)**:
`padMat2 r` is a ring homomorphism without identity from `M_2(ℝ)` into `M_{2+r}(ℝ)`. -/
theorem padMat2_mul (r : ℕ) (A B : Mat2) :
    padMat2 r (A * B) = padMat2 r A * padMat2 r B := by
  ext i j
  rw [Matrix.mul_apply, Fin.sum_univ_add]
  simp only [padMat2, Matrix.of_apply]
  have hTail :
      (∑ p : Fin r,
        (if hi : (i : ℕ) < 2 then
          if hk : ((Fin.natAdd 2 p : Fin (2 + r)) : ℕ) < 2 then A ⟨i, hi⟩ ⟨_, hk⟩ else 0
        else 0) *
        (if hk : ((Fin.natAdd 2 p : Fin (2 + r)) : ℕ) < 2 then
          if hj : (j : ℕ) < 2 then B ⟨_, hk⟩ ⟨j, hj⟩ else 0
        else 0)) = 0 := by
    refine Finset.sum_eq_zero fun p _ => ?_
    have hnot : ¬ (((Fin.natAdd 2 p : Fin (2 + r)) : ℕ) < 2) := by simp [Fin.natAdd]
    simp [hnot]
  rw [hTail, add_zero]
  by_cases hi : (i : ℕ) < 2
  · by_cases hj : (j : ℕ) < 2
    · simp only [hi, hj, ↓reduceDIte, Matrix.mul_apply]
      refine Finset.sum_congr rfl fun k _ => ?_
      have hk : ((Fin.castAdd r k : Fin (2 + r)) : ℕ) < 2 := by simp [Fin.castAdd, k.isLt]
      simp [hk, Fin.castAdd]
    · simp [hi, hj]
  · simp [hi]

/-- Direct-sum zero-padding commutes with `symModSq`:
`padMat2 r (symModSq X) = symModSq (padMat2 r X)` for all `r : ℕ` and `X ∈ M_2(ℝ)`. -/
theorem padMat2_symModSq (r : ℕ) (X : Mat2) :
    padMat2 r (symModSq X) = symModSq (padMat2 r X) := by
  unfold symModSq
  rw [padMat2_smul, padMat2_add, padMat2_mul, padMat2_mul, padMat2_transpose]

/-- **Proposition 4.2 (Trace Identity for Universal Diagonal Schatten `p`-Norm Validity)**:
Whenever `ModPR` and `ModPL` represent `|X|^p` and `|X^*|^p` with `Tr(|X^*|^p) = Tr(|X|^p)`,
the `p`-th power `(ModPR + ModPL)/2` of `|X|_{p,sym}` has trace identical to `Tr(|X|^p)`. -/
theorem diag_schatten_sym_modulus_p_pow_trace_eq {n : ℕ}
    (ModPR ModPL : Matrix (Fin n) (Fin n) ℝ)
    (hTr : Matrix.trace ModPL = Matrix.trace ModPR) :
    Matrix.trace ((1 / 2 : ℝ) • (ModPR + ModPL)) = Matrix.trace ModPR := by
  rw [Matrix.trace_smul, Matrix.trace_add, hTr, smul_eq_mul]
  ring

/-- **Proposition 4.2 (Diagonal `r = p` Schatten Norm Identity `‖|X|_{p,sym}‖_p = ‖X‖_p`)**:
For every exponent `p : ℝ` and dimension `n : ℕ`, whenever `Tr(ModPL) = Tr(ModPR)`
(valid for `ModPR = |X|^p` and `ModPL = |X^*|^p`), the diagonal `(p, p)` symmetric-modulus
functional `(Tr((ModPR + ModPL)/2))^{1/p}` coincides identically with `(Tr(ModPR))^{1/p} = ‖X‖_p`. -/
theorem diagonal_schatten_sym_modulus_identity {n : ℕ} (p : ℝ)
    (ModPR ModPL : Matrix (Fin n) (Fin n) ℝ)
    (hTr : Matrix.trace ModPL = Matrix.trace ModPR) :
    (Matrix.trace ((1 / 2 : ℝ) • (ModPR + ModPL))) ^ (1 / p) =
      (Matrix.trace ModPR) ^ (1 / p) := by
  rw [diag_schatten_sym_modulus_p_pow_trace_eq ModPR ModPL hTr]

end SymmetricModulusNorms
