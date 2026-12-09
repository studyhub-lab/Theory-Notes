import SymmetricModulusNorms.UniversalBreakdown
import SymmetricModulusNorms.QuadraticNormTheorem

/-!
# Arbitrary-Dimension (`n = 2 + r ≥ 2`) Operator-Norm Breakdown, Concrete `Mat2` Diagonal Schatten Identity, and Rational Off-Diagonal `(p = 1, r = 4)` & `(p = 1, r = 2)` Counterexamples

Closes four object-to-conjecture formalization bridges for Bourin–Zhang Conjecture 8.7:
1. Lifts the universal operator-norm failure `symModOpNorm2_universal_breakdown` from `2 × 2`
   matrices to arbitrary matrix dimension `n = 2 + r ≥ 2` via the genuine Rayleigh-Ritz spectral
   supremum `symEigMaxN` on `Matrix (Fin (2 + r)) (Fin (2 + r)) ℝ` (`padMat2_symEigMaxN_eq` and
   `symModOpNorm_all_dim_universal_breakdown`).
2. Instantiates Proposition 4.2 (`‖|X|_{p,sym}‖_p = ‖X‖_p`) directly on the concrete Sylvester
   functional calculus `symModMeanPow2 p X` (`symModMeanPow2_trace_eq_gram_schatten` and
   `symModSchattenDiag2_eq`).
3. Formalizes an exact rational-modulus off-diagonal counterexample at `(p, r) = (1, 4)`
   (`p1_schatten4_counterexample`) where `A = [[6, 5], [0, 6]]`, `B = [[2, 8], [1, 2]]`, and
   `A + B = [[8, 13], [1, 8]]` all admit rational right and left PSD moduli (`IsMatrixModulus2`)
   while strictly violating triangle inequality for `X ↦ ‖|X|_{1,sym}‖_4`.
4. Formalizes an exact rational-modulus intermediate Schatten-`2` (Frobenius / Hilbert-Schmidt)
   counterexample at `(p, r) = (1, 2)` (`p1_schatten2_frobenius_counterexample`) where
   `A = [[108, 26], [-24, 12]]`, `B = [[52, 19], [-19, -7]]`, and `A + B = [[160, 45], [-43, 5]]`
   all admit rational right and left PSD moduli (`IsMatrixModulus2`) while strictly violating
   triangle inequality for `X ↦ ‖|X|_{1,sym}‖_2` (`163.73 < 163.82`).
-/

noncomputable section

set_option linter.unusedSimpArgs false

open scoped BigOperators

namespace SymmetricModulusNorms

/-! ## 1. Rayleigh-Ritz Spectral Norm Lifting to Arbitrary Dimension `n = 2 + r ≥ 2` -/

/-- Euclidean squared vector norm `∑ i, (u i)^2` on `ℝ^m`. -/
def normSqN {m : ℕ} (u : Fin m → ℝ) : ℝ :=
  ∑ i : Fin m, (u i) ^ 2

/-- Quadratic form `uᵀ S u = ∑ i, ∑ j, u i * S i j * u j` on `M_m(ℝ)`. -/
def quadFormN {m : ℕ} (S : Matrix (Fin m) (Fin m) ℝ) (u : Fin m → ℝ) : ℝ :=
  ∑ i : Fin m, ∑ j : Fin m, u i * S i j * u j

/-- Rayleigh-Ritz maximum eigenvalue / PSD spectral norm `sup_{‖u‖₂² = 1} uᵀ S u` on `M_m(ℝ)`. -/
def symEigMaxN {m : ℕ} (S : Matrix (Fin m) (Fin m) ℝ) : ℝ :=
  sSup {y : ℝ | ∃ u : Fin m → ℝ, normSqN u = 1 ∧ y = quadFormN S u}

@[simp] lemma padMat2_castAdd_castAdd (r : ℕ) (S : Mat2) (i j : Fin 2) :
    padMat2 r S (Fin.castAdd r i) (Fin.castAdd r j) = S i j := by
  unfold padMat2
  have hi : ((Fin.castAdd r i : Fin (2 + r)) : ℕ) < 2 := by simp [Fin.castAdd, i.isLt]
  have hj : ((Fin.castAdd r j : Fin (2 + r)) : ℕ) < 2 := by simp [Fin.castAdd, j.isLt]
  simp [hi, hj, Fin.castAdd]

@[simp] lemma padMat2_natAdd_left (r : ℕ) (S : Mat2) (p : Fin r) (j : Fin (2 + r)) :
    padMat2 r S (Fin.natAdd 2 p) j = 0 := by
  unfold padMat2
  have hp : ¬ (((Fin.natAdd 2 p : Fin (2 + r)) : ℕ) < 2) := by simp [Fin.natAdd]
  simp [hp]

@[simp] lemma padMat2_natAdd_right (r : ℕ) (S : Mat2) (i : Fin (2 + r)) (p : Fin r) :
    padMat2 r S i (Fin.natAdd 2 p) = 0 := by
  unfold padMat2
  have hp : ¬ (((Fin.natAdd 2 p : Fin (2 + r)) : ℕ) < 2) := by simp [Fin.natAdd]
  by_cases hi : (i : ℕ) < 2 <;> simp [hi, hp]

lemma quadFormN_padMat2 (r : ℕ) (S : Mat2) (u : Fin (2 + r) → ℝ) :
    quadFormN (padMat2 r S) u = quadForm2 S (fun i => u (Fin.castAdd r i)) := by
  unfold quadFormN quadForm2
  simp only [Fin.sum_univ_add, padMat2_natAdd_left, padMat2_natAdd_right,
    padMat2_castAdd_castAdd, mul_zero, zero_mul, Finset.sum_const_zero, add_zero,
    Fin.sum_univ_two]
  ring

lemma normSq2_proj_le_normSqN (r : ℕ) (u : Fin (2 + r) → ℝ) :
    normSq2 (fun i => u (Fin.castAdd r i)) ≤ normSqN u := by
  unfold normSqN normSq2
  rw [Fin.sum_univ_add, Fin.sum_univ_two]
  have htail : 0 ≤ ∑ p : Fin r, (u (Fin.natAdd 2 p)) ^ 2 :=
    Finset.sum_nonneg fun p _ => sq_nonneg _
  linarith

/-- Every symmetric `2 × 2` real matrix attains `symEigMax2 S` at an explicit unit vector. -/
lemma exists_unit_eigvec_symEigMax2 (S : Mat2) (hSym : S 0 1 = S 1 0) :
    ∃ v : Fin 2 → ℝ, normSq2 v = 1 ∧ quadForm2 S v = symEigMax2 S := by
  by_cases hb : S 0 1 = 0
  · have hb1 : S 1 0 = 0 := by linarith
    have hDisc : symDisc2 S = (S 0 0 - S 1 1) ^ 2 := by
      unfold symDisc2; rw [hb]; ring
    by_cases hle : S 1 1 ≤ S 0 0
    · refine ⟨mkVec2 1 0, ?_, ?_⟩
      · unfold normSq2 mkVec2; simp
      · unfold quadForm2 symEigMax2 mkVec2
        rw [hDisc, Real.sqrt_sq (by linarith)]
        simp [hb, hb1]; try ring
    · have hlt : S 0 0 < S 1 1 := lt_of_not_ge hle
      refine ⟨mkVec2 0 1, ?_, ?_⟩
      · unfold normSq2 mkVec2; simp
      · unfold quadForm2 symEigMax2 mkVec2
        have hDisc' : (S 0 0 - S 1 1) ^ 2 = (S 1 1 - S 0 0) ^ 2 := by ring
        rw [hDisc, hDisc', Real.sqrt_sq (by linarith)]
        simp [hb, hb1]; try ring
  · set d : ℝ := S 0 0 - S 1 1
    set b : ℝ := S 0 1
    set R : ℝ := Real.sqrt (symDisc2 S)
    have hR_sq : R ^ 2 = d ^ 2 + 4 * b ^ 2 := by
      simpa [R, symDisc2, d, b] using Real.sq_sqrt (symDisc2_nonneg S)
    let w0 : ℝ := 2 * b
    let w1 : ℝ := R - d
    let N : ℝ := w0 ^ 2 + w1 ^ 2
    have hw0_ne : w0 ≠ 0 := mul_ne_zero two_ne_zero hb
    have hN_pos : 0 < N := by
      dsimp [N]; nlinarith [sq_pos_of_ne_zero hw0_ne, sq_nonneg w1]
    have hN_ne : N ≠ 0 := ne_of_gt hN_pos
    let s : ℝ := Real.sqrt N
    have hs_pos : 0 < s := Real.sqrt_pos.mpr hN_pos
    have hs_ne : s ≠ 0 := ne_of_gt hs_pos
    have hs_sq : s ^ 2 = N := Real.sq_sqrt (le_of_lt hN_pos)
    refine ⟨mkVec2 (w0 / s) (w1 / s), ?_, ?_⟩
    · unfold normSq2 mkVec2
      simp only [↓reduceIte, show ¬((1 : Fin 2) = 0) by decide]
      calc (w0 / s) ^ 2 + (w1 / s) ^ 2 = (w0 ^ 2 + w1 ^ 2) / s ^ 2 := by rw [div_pow, div_pow, add_div]
        _ = N / N := by rw [hs_sq]
        _ = 1 := div_self hN_ne
    · unfold quadForm2 symEigMax2 mkVec2
      rw [← hSym]
      simp only [↓reduceIte, show ¬((1 : Fin 2) = 0) by decide]
      change (w0 / s) * (S 0 0 * (w0 / s) + b * (w1 / s)) +
          (w1 / s) * (b * (w0 / s) + S 1 1 * (w1 / s)) =
        (S 0 0 + S 1 1 + R) / 2
      have hId : (S 0 0 * w0 ^ 2 + 2 * b * w0 * w1 + S 1 1 * w1 ^ 2) -
          ((S 0 0 + S 1 1 + R) / 2) * N = 0 := by
        dsimp [N, w0, w1, d]
        linear_combination -(1 / 2) * (R - (S 0 0 - S 1 1)) * hR_sq
      have hScale :
          (w0 / s) * (S 0 0 * (w0 / s) + b * (w1 / s)) +
            (w1 / s) * (b * (w0 / s) + S 1 1 * (w1 / s)) =
          (S 0 0 * w0 ^ 2 + 2 * b * w0 * w1 + S 1 1 * w1 ^ 2) / s ^ 2 := by
        field_simp [hs_ne]; try ring
      rw [hScale, hs_sq, div_eq_iff hN_ne]
      linarith

/-- Direct-sum zero-padding `padMat2 r S` preserves the Rayleigh-Ritz maximum eigenvalue
whenever `S` is symmetric and `0 ≤ symEigMax2 S`. -/
theorem padMat2_symEigMaxN_eq (r : ℕ) (S : Mat2) (hSym : S 0 1 = S 1 0)
    (hMax : 0 ≤ symEigMax2 S) :
    symEigMaxN (padMat2 r S) = symEigMax2 S := by
  let T : Set ℝ := {y : ℝ | ∃ u : Fin (2 + r) → ℝ, normSqN u = 1 ∧ y = quadFormN (padMat2 r S) u}
  have hUpper : ∀ y ∈ T, y ≤ symEigMax2 S := by
    rintro y ⟨u, hu1, rfl⟩
    rw [quadFormN_padMat2]
    have h1 := quadForm2_le_symEigMax2 S hSym (fun i => u (Fin.castAdd r i))
    have h2 : normSq2 (fun i => u (Fin.castAdd r i)) ≤ 1 := by
      linarith [normSq2_proj_le_normSqN r u, hu1]
    have h3 : symEigMax2 S * normSq2 (fun i => u (Fin.castAdd r i)) ≤ symEigMax2 S * 1 :=
      mul_le_mul_of_nonneg_left h2 hMax
    linarith
  rcases exists_unit_eigvec_symEigMax2 S hSym with ⟨v, hv_norm, hv_qf⟩
  let u_wit : Fin (2 + r) → ℝ := fun k => if hk : (k : ℕ) < 2 then v ⟨k, hk⟩ else 0
  have hu_proj : (fun i : Fin 2 => u_wit (Fin.castAdd r i)) = v := by
    funext i
    dsimp [u_wit]
    have hi : ((Fin.castAdd r i : Fin (2 + r)) : ℕ) < 2 := by simp [Fin.castAdd, i.isLt]
    simp [hi, Fin.castAdd]
  have hu_norm : normSqN u_wit = 1 := by
    unfold normSqN
    rw [Fin.sum_univ_add, Fin.sum_univ_two]
    have htail : (∑ p : Fin r, (u_wit (Fin.natAdd 2 p)) ^ 2) = 0 := by
      refine Finset.sum_eq_zero fun p _ => ?_
      dsimp [u_wit]
      have hp : ¬ (((Fin.natAdd 2 p : Fin (2 + r)) : ℕ) < 2) := by simp [Fin.natAdd]
      simp [hp]
    rw [htail, add_zero]
    have hhead : (u_wit (Fin.castAdd r 0)) ^ 2 + (u_wit (Fin.castAdd r 1)) ^ 2 = normSq2 v := by
      have h0 := congr_fun hu_proj 0
      have h1 := congr_fun hu_proj 1
      unfold normSq2
      rw [h0, h1]
    rw [hhead, hv_norm]
  have hmem : symEigMax2 S ∈ T := by
    refine ⟨u_wit, hu_norm, ?_⟩
    rw [quadFormN_padMat2, hu_proj, hv_qf]
  have hBdd : BddAbove T := ⟨symEigMax2 S, hUpper⟩
  unfold symEigMaxN
  exact le_antisymm (csSup_le ⟨symEigMax2 S, hmem⟩ hUpper) (le_csSup hBdd hmem)

lemma psdPow2_symm (q : ℝ) (S : Mat2) (hSym : S 0 1 = S 1 0) :
    (psdPow2 q S) 0 1 = (psdPow2 q S) 1 0 := by
  unfold psdPow2
  split_ifs with hR
  · simp [Matrix.smul_apply, Matrix.one_apply]
  · simp [Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul, hSym]

lemma symModMeanPow2_symm_and_eigMax_nonneg (p : ℝ) (X : Mat2) :
    (symModMeanPow2 p X) 0 1 = (symModMeanPow2 p X) 1 0 ∧
    0 ≤ symEigMax2 (symModMeanPow2 p X) := by
  have hSym1 : (X.transpose * X) 0 1 = (X.transpose * X) 1 0 := by
    simp [Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_two]; ring
  have hSym2 : (X * X.transpose) 0 1 = (X * X.transpose) 1 0 := by
    simp [Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_two]; ring
  have hMeanSym : (symModMeanPow2 p X) 0 1 = (symModMeanPow2 p X) 1 0 := by
    unfold symModMeanPow2
    simp [Matrix.smul_apply, Matrix.add_apply, smul_eq_mul,
      psdPow2_symm (p / 2) _ hSym1, psdPow2_symm (p / 2) _ hSym2]
  have hg1 := symEigMin2_gram_nonneg X
  have hg2 := symEigMin2_gram_nonneg X.transpose
  rw [Matrix.transpose_transpose] at hg2
  have ht1 := psdPow2_trace_nonneg (r := p / 2) hg1.1 hg1.2
  have ht2 := psdPow2_trace_nonneg (r := p / 2) hg2.1 hg2.2
  have htr1_nn : 0 ≤ trace2 (psdPow2 (p / 2) (X.transpose * X)) := by
    rw [ht1.2]
    split_ifs with hR0
    · have h0 : 0 ≤ ((X.transpose * X) 0 0 + (X.transpose * X) 1 1) / 2 := by
        have hm := hg1.1; unfold symEigMin2 at hm; rw [hR0] at hm; linarith
      exact mul_nonneg (by norm_num) (Real.rpow_nonneg h0 _)
    · exact ht1.1
  have htr2_nn : 0 ≤ trace2 (psdPow2 (p / 2) (X * X.transpose)) := by
    rw [ht2.2]
    split_ifs with hR0
    · have h0 : 0 ≤ ((X * X.transpose) 0 0 + (X * X.transpose) 1 1) / 2 := by
        have hm := hg2.1; unfold symEigMin2 at hm; rw [hR0] at hm; linarith
      exact mul_nonneg (by norm_num) (Real.rpow_nonneg h0 _)
    · exact ht2.1
  have htr_M_nn : 0 ≤ (symModMeanPow2 p X) 0 0 + (symModMeanPow2 p X) 1 1 := by
    unfold symModMeanPow2 trace2 at *
    simp only [Matrix.smul_apply, Matrix.add_apply, smul_eq_mul]
    linarith
  refine ⟨hMeanSym, ?_⟩
  unfold symEigMax2
  linarith [Real.sqrt_nonneg (symDisc2 (symModMeanPow2 p X)), htr_M_nn]

/-- Genuine `(2 + r) × (2 + r)` Rayleigh-Ritz operator norm of the direct-sum zero-padded
symmetric `p`-modulus `padMat2 r (symModMeanPow2 p X)`. -/
def symModOpNormN (r : ℕ) (p : ℝ) (X : Mat2) : ℝ :=
  (symEigMaxN (padMat2 r (symModMeanPow2 p X))) ^ (1 / p)

theorem symModOpNormN_eq_symModOpNorm2 (r : ℕ) (p : ℝ) (X : Mat2) :
    symModOpNormN r p X = symModOpNorm2 p X := by
  rcases symModMeanPow2_symm_and_eigMax_nonneg p X with ⟨hSym, hMax⟩
  unfold symModOpNormN symModOpNorm2
  rw [padMat2_symEigMaxN_eq r _ hSym hMax]

/-- **All-Dimension (`n = 2 + r ≥ 2`) Universal Operator-Norm Breakdown Theorem**:
For every dimension `n = 2 + r ≥ 2` (`r : ℕ`) and every exponent `p ∈ [1, ∞) \ {2}`, there exist
`2 × 2` blocks `A, B` whose padded `(2 + r) × (2 + r)` symmetric `p`-moduli strictly violate
triangle inequality under the `(2 + r) × (2 + r)` Rayleigh-Ritz spectral norm `symModOpNormN r p`. -/
theorem symModOpNorm_all_dim_universal_breakdown (r : ℕ) {p : ℝ} (hp : 1 ≤ p) (hne : p ≠ 2) :
    ∃ A B : Mat2,
      symModOpNormN r p A + symModOpNormN r p B < symModOpNormN r p (A + B) := by
  rcases symModOpNorm2_universal_breakdown hp hne with ⟨A, B, hviol⟩
  refine ⟨A, B, ?_⟩
  rwa [symModOpNormN_eq_symModOpNorm2, symModOpNormN_eq_symModOpNorm2,
    symModOpNormN_eq_symModOpNorm2]

/-! ## 2. Concrete `Mat2` Diagonal Schatten `p`-Norm Identity (`Proposition 4.2`) -/

lemma gram_left_right_eigs_eq (X : Mat2) :
    (X * X.transpose) 0 0 + (X * X.transpose) 1 1 =
      (X.transpose * X) 0 0 + (X.transpose * X) 1 1 ∧
    symDisc2 (X * X.transpose) = symDisc2 (X.transpose * X) ∧
    symEigMax2 (X * X.transpose) = symEigMax2 (X.transpose * X) ∧
    symEigMin2 (X * X.transpose) = symEigMin2 (X.transpose * X) := by
  have htr : (X * X.transpose) 0 0 + (X * X.transpose) 1 1 =
      (X.transpose * X) 0 0 + (X.transpose * X) 1 1 := by
    simp [Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_two]; ring
  have hdisc : symDisc2 (X * X.transpose) = symDisc2 (X.transpose * X) := by
    unfold symDisc2
    simp [Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_two]; ring
  refine ⟨htr, hdisc, ?_, ?_⟩
  · unfold symEigMax2; rw [htr, hdisc]
  · unfold symEigMin2; rw [htr, hdisc]

lemma psdPow2_trace_exact (q : ℝ) (S : Mat2)
    (hmin : 0 ≤ symEigMin2 S) (hmax : 0 ≤ symEigMax2 S) :
    trace2 (psdPow2 q S) = (symEigMax2 S) ^ q + (symEigMin2 S) ^ q := by
  rw [(psdPow2_trace_nonneg (r := q) hmin hmax).2]
  split_ifs with hR0
  · unfold symEigMax2 symEigMin2
    rw [hR0, add_zero, sub_zero]
    ring
  · rfl

/-- **Concrete `Mat2` Proposition 4.2 (Trace Identity on `symModMeanPow2`)**:
For every real exponent `p` and every `X ∈ M_2(ℝ)`, the trace of `symModMeanPow2 p X` equals
`(λ_max(Xᵀ X))^{p/2} + (λ_min(Xᵀ X))^{p/2} = σ₁(X)^p + σ₂(X)^p`. -/
theorem symModMeanPow2_trace_eq_gram_schatten (p : ℝ) (X : Mat2) :
    trace2 (symModMeanPow2 p X) =
      (symEigMax2 (X.transpose * X)) ^ (p / 2) + (symEigMin2 (X.transpose * X)) ^ (p / 2) := by
  have hg1 := symEigMin2_gram_nonneg X
  have hg2 := symEigMin2_gram_nonneg X.transpose
  rw [Matrix.transpose_transpose] at hg2
  rcases gram_left_right_eigs_eq X with ⟨_, _, hmax_eq, hmin_eq⟩
  have ht1 := psdPow2_trace_exact (p / 2) (X.transpose * X) hg1.1 hg1.2
  have ht2 := psdPow2_trace_exact (p / 2) (X * X.transpose) hg2.1 hg2.2
  rw [hmax_eq, hmin_eq] at ht2
  have hlin : trace2 (symModMeanPow2 p X) =
      (1 / 2 : ℝ) * (trace2 (psdPow2 (p / 2) (X.transpose * X)) +
        trace2 (psdPow2 (p / 2) (X * X.transpose))) := by
    unfold symModMeanPow2 trace2
    simp [Matrix.smul_apply, Matrix.add_apply, smul_eq_mul]; ring
  rw [hlin, ht1, ht2]
  ring

/-- **Concrete `Mat2` Proposition 4.2 (Diagonal `(p, p)` Schatten Norm Identity)**:
`(Tr(|X|_{p,sym}^p))^{1/p} = (σ₁(X)^p + σ₂(X)^p)^{1/p} = ‖X‖_p` for all `p : ℝ` and `X ∈ M_2(ℝ)`. -/
theorem symModSchattenDiag2_eq (p : ℝ) (X : Mat2) :
    (trace2 (symModMeanPow2 p X)) ^ (1 / p) =
      ((symEigMax2 (X.transpose * X)) ^ (p / 2) +
        (symEigMin2 (X.transpose * X)) ^ (p / 2)) ^ (1 / p) := by
  rw [symModMeanPow2_trace_eq_gram_schatten p X]

/-! ## 3. Exact Rational-Modulus Off-Diagonal Counterexample at `(p, r) = (1, 4)` -/

def matA_s14 : Mat2 := mkMat2 6 5 0 6
def matB_s14 : Mat2 := mkMat2 2 8 1 2

def modRA_s14 : Mat2 := mkMat2 (72 / 13) (30 / 13) (30 / 13) (97 / 13)
def modLA_s14 : Mat2 := mkMat2 (97 / 13) (30 / 13) (30 / 13) (72 / 13)
def modRB_s14 : Mat2 := mkMat2 1 2 2 8
def modLB_s14 : Mat2 := mkMat2 8 2 2 1
def modRAB_s14 : Mat2 := mkMat2 (29 / 5) (28 / 5) (28 / 5) (71 / 5)
def modLAB_s14 : Mat2 := mkMat2 (71 / 5) (28 / 5) (28 / 5) (29 / 5)

def symMod1_A_s14 : Mat2 := (1 / 2 : ℝ) • (modRA_s14 + modLA_s14)
def symMod1_B_s14 : Mat2 := (1 / 2 : ℝ) • (modRB_s14 + modLB_s14)
def symMod1_AB_s14 : Mat2 := (1 / 2 : ℝ) • (modRAB_s14 + modLAB_s14)

/-- Schatten-`4` norm `(Tr(M^4))^{1/4}` of a `2 × 2` symmetric PSD matrix `M = |X|_{1,sym}`. -/
def schatten4OfMat2 (M : Mat2) : ℝ :=
  Real.sqrt (Real.sqrt (trace2 ((M * M) * (M * M))))

private lemma isMatrixModulus2_of_pos_det {X M : Mat2}
    (hSym : M.transpose = M)
    (h00 : 0 < M 0 0)
    (hDet : 0 ≤ M 0 0 * M 1 1 - (M 0 1) ^ 2)
    (hSq : M * M = X.transpose * X) :
    IsMatrixModulus2 X M := by
  refine ⟨hSym, fun u => ?_, hSq⟩
  have hM10 : M 1 0 = M 0 1 := by
    have := congr_arg (fun T => T 0 1) hSym
    simpa [Matrix.transpose_apply] using this
  unfold quadForm2
  rw [hM10]
  have hId : M 0 0 * (u 0 * (M 0 0 * u 0 + M 0 1 * u 1) + u 1 * (M 0 1 * u 0 + M 1 1 * u 1)) =
      (M 0 0 * u 0 + M 0 1 * u 1) ^ 2 + (M 0 0 * M 1 1 - (M 0 1) ^ 2) * (u 1) ^ 2 := by
    ring
  have hRHS : 0 ≤ (M 0 0 * u 0 + M 0 1 * u 1) ^ 2 + (M 0 0 * M 1 1 - (M 0 1) ^ 2) * (u 1) ^ 2 :=
    add_nonneg (sq_nonneg _) (mul_nonneg hDet (sq_nonneg _))
  exact nonneg_of_mul_nonneg_right (by linarith [hId, hRHS]) h00

/-- **Off-Diagonal `(p = 1, r = 4)` Rational-Modulus Schatten-`4` Counterexample**:
For `A = [[6, 5], [0, 6]]` and `B = [[2, 8], [1, 2]]`, all six right and left PSD moduli
`|A|, |Aᵀ|, |B|, |Bᵀ|, |A+B|, |(A+B)ᵀ|` have exact rational entries (`IsMatrixModulus2`),
while `‖|A|_{1,sym}‖_4 + ‖|B|_{1,sym}‖_4 < 31/2 = 15.5 < 78/5 = 15.6 < ‖|A + B|_{1,sym}‖_4`,
demonstrating that even at `p = 1` (where `r = 1` trace norm is genuinely a norm), off-diagonal
Schatten `r`-norms (`r = 4`) fail triangle inequality. -/
theorem p1_schatten4_counterexample :
    IsMatrixModulus2 matA_s14 modRA_s14 ∧
    IsMatrixModulus2 matA_s14.transpose modLA_s14 ∧
    IsMatrixModulus2 matB_s14 modRB_s14 ∧
    IsMatrixModulus2 matB_s14.transpose modLB_s14 ∧
    IsMatrixModulus2 (matA_s14 + matB_s14) modRAB_s14 ∧
    IsMatrixModulus2 (matA_s14 + matB_s14).transpose modLAB_s14 ∧
    schatten4OfMat2 symMod1_A_s14 + schatten4OfMat2 symMod1_B_s14 <
      schatten4OfMat2 symMod1_AB_s14 := by
  have hRA : IsMatrixModulus2 matA_s14 modRA_s14 := by
    refine isMatrixModulus2_of_pos_det ?_ (by simp [modRA_s14, mkMat2]; try norm_num)
      (by simp [modRA_s14, mkMat2]; try norm_num) ?_
    · ext i j; fin_cases i <;> fin_cases j <;> simp [modRA_s14, mkMat2, Matrix.transpose_apply]
    · ext i j; fin_cases i <;> fin_cases j <;>
        simp [modRA_s14, matA_s14, mkMat2, Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_two] <;>
        try norm_num
  have hLA : IsMatrixModulus2 matA_s14.transpose modLA_s14 := by
    refine isMatrixModulus2_of_pos_det ?_ (by simp [modLA_s14, mkMat2]; try norm_num)
      (by simp [modLA_s14, mkMat2]; try norm_num) ?_
    · ext i j; fin_cases i <;> fin_cases j <;> simp [modLA_s14, mkMat2, Matrix.transpose_apply]
    · ext i j; fin_cases i <;> fin_cases j <;>
        simp [modLA_s14, matA_s14, mkMat2, Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_two] <;>
        try norm_num
  have hRB : IsMatrixModulus2 matB_s14 modRB_s14 := by
    refine isMatrixModulus2_of_pos_det ?_ (by simp [modRB_s14, mkMat2]; try norm_num)
      (by simp [modRB_s14, mkMat2]; try norm_num) ?_
    · ext i j; fin_cases i <;> fin_cases j <;> simp [modRB_s14, mkMat2, Matrix.transpose_apply]
    · ext i j; fin_cases i <;> fin_cases j <;>
        simp [modRB_s14, matB_s14, mkMat2, Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_two] <;>
        try norm_num
  have hLB : IsMatrixModulus2 matB_s14.transpose modLB_s14 := by
    refine isMatrixModulus2_of_pos_det ?_ (by simp [modLB_s14, mkMat2]; try norm_num)
      (by simp [modLB_s14, mkMat2]; try norm_num) ?_
    · ext i j; fin_cases i <;> fin_cases j <;> simp [modLB_s14, mkMat2, Matrix.transpose_apply]
    · ext i j; fin_cases i <;> fin_cases j <;>
        simp [modLB_s14, matB_s14, mkMat2, Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_two] <;>
        try norm_num
  have hRAB : IsMatrixModulus2 (matA_s14 + matB_s14) modRAB_s14 := by
    refine isMatrixModulus2_of_pos_det ?_ (by simp [modRAB_s14, mkMat2]; try norm_num)
      (by simp [modRAB_s14, mkMat2]; try norm_num) ?_
    · ext i j; fin_cases i <;> fin_cases j <;> simp [modRAB_s14, mkMat2, Matrix.transpose_apply]
    · ext i j; fin_cases i <;> fin_cases j <;>
        simp [modRAB_s14, matA_s14, matB_s14, mkMat2, Matrix.add_apply, Matrix.mul_apply,
          Matrix.transpose_apply, Fin.sum_univ_two] <;> try norm_num
  have hLAB : IsMatrixModulus2 (matA_s14 + matB_s14).transpose modLAB_s14 := by
    refine isMatrixModulus2_of_pos_det ?_ (by simp [modLAB_s14, mkMat2]; try norm_num)
      (by simp [modLAB_s14, mkMat2]; try norm_num) ?_
    · ext i j; fin_cases i <;> fin_cases j <;> simp [modLAB_s14, mkMat2, Matrix.transpose_apply]
    · ext i j; fin_cases i <;> fin_cases j <;>
        simp [modLAB_s14, matA_s14, matB_s14, mkMat2, Matrix.add_apply, Matrix.mul_apply,
          Matrix.transpose_apply, Fin.sum_univ_two] <;> try norm_num
  have hNormA : schatten4OfMat2 symMod1_A_s14 < 179 / 20 := by
    unfold schatten4OfMat2
    refine fourth_root_lt_of_lt_pow4 (by norm_num) ?_
    unfold trace2 symMod1_A_s14 modRA_s14 modLA_s14 mkMat2
    simp [Matrix.mul_apply, Matrix.smul_apply, Matrix.add_apply, Fin.sum_univ_two, smul_eq_mul]
    norm_num
  have hNormB : schatten4OfMat2 symMod1_B_s14 < 131 / 20 := by
    unfold schatten4OfMat2
    refine fourth_root_lt_of_lt_pow4 (by norm_num) ?_
    unfold trace2 symMod1_B_s14 modRB_s14 modLB_s14 mkMat2
    simp [Matrix.mul_apply, Matrix.smul_apply, Matrix.add_apply, Fin.sum_univ_two, smul_eq_mul]
    norm_num
  have hNormAB : 78 / 5 < schatten4OfMat2 symMod1_AB_s14 := by
    unfold schatten4OfMat2
    refine lt_fourth_root_of_pow4_lt (by norm_num) ?_
    unfold trace2 symMod1_AB_s14 modRAB_s14 modLAB_s14 mkMat2
    simp [Matrix.mul_apply, Matrix.smul_apply, Matrix.add_apply, Fin.sum_univ_two, smul_eq_mul]
    norm_num
  exact ⟨hRA, hLA, hRB, hLB, hRAB, hLAB, by linarith⟩

/-! ## 4. Exact Rational-Modulus Intermediate Schatten-`2` (Frobenius) Counterexample at `(p, r) = (1, 2)` -/

def matA_s12 : Mat2 := mkMat2 108 26 (-24) 12
def matB_s12 : Mat2 := mkMat2 52 19 (-19) (-7)

def modRA_s12 : Mat2 := mkMat2 (1416 / 13) (252 / 13) (252 / 13) (274 / 13)
def modLA_s12 : Mat2 := mkMat2 (1426 / 13) (-228 / 13) (-228 / 13) (264 / 13)
def modRB_s12 : Mat2 := mkMat2 52 19 19 7
def modLB_s12 : Mat2 := mkMat2 52 (-19) (-19) 7
def modRAB_s12 : Mat2 := mkMat2 (2744 / 17) (635 / 17) (635 / 17) (435 / 17)
def modLAB_s12 : Mat2 := mkMat2 (2760 / 17) (-605 / 17) (-605 / 17) (419 / 17)

def symMod1_A_s12 : Mat2 := (1 / 2 : ℝ) • (modRA_s12 + modLA_s12)
def symMod1_B_s12 : Mat2 := (1 / 2 : ℝ) • (modRB_s12 + modLB_s12)
def symMod1_AB_s12 : Mat2 := (1 / 2 : ℝ) • (modRAB_s12 + modLAB_s12)

/-- Schatten-`2` (Frobenius / Hilbert-Schmidt) norm `(Tr(Mᵀ M))^{1/2}` on `M_2(ℝ)`. -/
def frobOfMat2 (M : Mat2) : ℝ :=
  Real.sqrt (trace2 (M.transpose * M))

private lemma sqrt_lt_of_lt_sq_nonneg {x c : ℝ} (hx : 0 ≤ x) (hc : 0 ≤ c) (h : x < c ^ 2) :
    Real.sqrt x < c := by
  have hsq : (Real.sqrt x) ^ 2 < c ^ 2 := by rwa [Real.sq_sqrt hx]
  nlinarith [Real.sqrt_nonneg x]

private lemma lt_sqrt_of_sq_lt_nonneg {x c : ℝ} (hc : 0 ≤ c) (h : c ^ 2 < x) :
    c < Real.sqrt x := by
  have hx : 0 ≤ x := le_trans (sq_nonneg c) (le_of_lt h)
  have hsq : c ^ 2 < (Real.sqrt x) ^ 2 := by rwa [Real.sq_sqrt hx]
  nlinarith [Real.sqrt_nonneg x]

/-- **Intermediate `(p = 1, r = 2)` Rational-Modulus Frobenius / Schatten-`2` Counterexample**:
For `A = [[108, 26], [-24, 12]]` and `B = [[52, 19], [-19, -7]]`, all six right and left PSD
moduli `|A|, |Aᵀ|, |B|, |Bᵀ|, |A+B|, |(A+B)ᵀ|` have exact rational entries (`IsMatrixModulus2`),
while `‖|A|_{1,sym}‖_2 + ‖|B|_{1,sym}‖_2 < 5563/50 + 5247/100 = 16373/100 < 8191/50 < ‖|A + B|_{1,sym}‖_2`,
refuting triangle inequality for the intermediate Hilbert-Schmidt / Frobenius norm `X ↦ ‖|X|_{1,sym}‖_2`. -/
theorem p1_schatten2_frobenius_counterexample :
    IsMatrixModulus2 matA_s12 modRA_s12 ∧
    IsMatrixModulus2 matA_s12.transpose modLA_s12 ∧
    IsMatrixModulus2 matB_s12 modRB_s12 ∧
    IsMatrixModulus2 matB_s12.transpose modLB_s12 ∧
    IsMatrixModulus2 (matA_s12 + matB_s12) modRAB_s12 ∧
    IsMatrixModulus2 (matA_s12 + matB_s12).transpose modLAB_s12 ∧
    frobOfMat2 symMod1_A_s12 + frobOfMat2 symMod1_B_s12 <
      frobOfMat2 symMod1_AB_s12 := by
  have hRA : IsMatrixModulus2 matA_s12 modRA_s12 := by
    refine isMatrixModulus2_of_pos_det ?_ (by simp [modRA_s12, mkMat2]; try norm_num)
      (by simp [modRA_s12, mkMat2]; try norm_num) ?_
    · ext i j; fin_cases i <;> fin_cases j <;> simp [modRA_s12, mkMat2, Matrix.transpose_apply]
    · ext i j; fin_cases i <;> fin_cases j <;>
        simp [modRA_s12, matA_s12, mkMat2, Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_two] <;>
        try norm_num
  have hLA : IsMatrixModulus2 matA_s12.transpose modLA_s12 := by
    refine isMatrixModulus2_of_pos_det ?_ (by simp [modLA_s12, mkMat2]; try norm_num)
      (by simp [modLA_s12, mkMat2]; try norm_num) ?_
    · ext i j; fin_cases i <;> fin_cases j <;> simp [modLA_s12, mkMat2, Matrix.transpose_apply]
    · ext i j; fin_cases i <;> fin_cases j <;>
        simp [modLA_s12, matA_s12, mkMat2, Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_two] <;>
        try norm_num
  have hRB : IsMatrixModulus2 matB_s12 modRB_s12 := by
    refine isMatrixModulus2_of_pos_det ?_ (by simp [modRB_s12, mkMat2]; try norm_num)
      (by simp [modRB_s12, mkMat2]; try norm_num) ?_
    · ext i j; fin_cases i <;> fin_cases j <;> simp [modRB_s12, mkMat2, Matrix.transpose_apply]
    · ext i j; fin_cases i <;> fin_cases j <;>
        simp only [Fin.zero_eta, Fin.mk_one, modRB_s12, matB_s12, mkMat2,
          Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_two] <;>
        try norm_num
  have hLB : IsMatrixModulus2 matB_s12.transpose modLB_s12 := by
    refine isMatrixModulus2_of_pos_det ?_ (by simp [modLB_s12, mkMat2]; try norm_num)
      (by simp [modLB_s12, mkMat2]; try norm_num) ?_
    · ext i j; fin_cases i <;> fin_cases j <;> simp [modLB_s12, mkMat2, Matrix.transpose_apply]
    · ext i j; fin_cases i <;> fin_cases j <;>
        simp only [Fin.zero_eta, Fin.mk_one, modLB_s12, matB_s12, mkMat2,
          Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_two] <;>
        try norm_num
  have hRAB : IsMatrixModulus2 (matA_s12 + matB_s12) modRAB_s12 := by
    refine isMatrixModulus2_of_pos_det ?_ (by simp [modRAB_s12, mkMat2]; try norm_num)
      (by simp [modRAB_s12, mkMat2]; try norm_num) ?_
    · ext i j; fin_cases i <;> fin_cases j <;> simp [modRAB_s12, mkMat2, Matrix.transpose_apply]
    · ext i j; fin_cases i <;> fin_cases j <;>
        simp [modRAB_s12, matA_s12, matB_s12, mkMat2, Matrix.add_apply, Matrix.mul_apply,
          Matrix.transpose_apply, Fin.sum_univ_two] <;> try norm_num
  have hLAB : IsMatrixModulus2 (matA_s12 + matB_s12).transpose modLAB_s12 := by
    refine isMatrixModulus2_of_pos_det ?_ (by simp [modLAB_s12, mkMat2]; try norm_num)
      (by simp [modLAB_s12, mkMat2]; try norm_num) ?_
    · ext i j; fin_cases i <;> fin_cases j <;> simp [modLAB_s12, mkMat2, Matrix.transpose_apply]
    · ext i j; fin_cases i <;> fin_cases j <;>
        simp [modLAB_s12, matA_s12, matB_s12, mkMat2, Matrix.add_apply, Matrix.mul_apply,
          Matrix.transpose_apply, Fin.sum_univ_two] <;> try norm_num
  have hNormA : frobOfMat2 symMod1_A_s12 < 5563 / 50 := by
    unfold frobOfMat2
    refine sqrt_lt_of_lt_sq_nonneg ?_ (by norm_num) ?_
    · unfold trace2 symMod1_A_s12 modRA_s12 modLA_s12 mkMat2
      simp [Matrix.mul_apply, Matrix.transpose_apply, Matrix.smul_apply, Matrix.add_apply,
        Fin.sum_univ_two, smul_eq_mul]
      norm_num
    · unfold trace2 symMod1_A_s12 modRA_s12 modLA_s12 mkMat2
      simp [Matrix.mul_apply, Matrix.transpose_apply, Matrix.smul_apply, Matrix.add_apply,
        Fin.sum_univ_two, smul_eq_mul]
      norm_num
  have hNormB : frobOfMat2 symMod1_B_s12 < 5247 / 100 := by
    unfold frobOfMat2
    refine sqrt_lt_of_lt_sq_nonneg ?_ (by norm_num) ?_
    · unfold trace2 symMod1_B_s12 modRB_s12 modLB_s12 mkMat2
      simp [Matrix.mul_apply, Matrix.transpose_apply, Matrix.smul_apply, Matrix.add_apply,
        Fin.sum_univ_two, smul_eq_mul]
      norm_num
    · unfold trace2 symMod1_B_s12 modRB_s12 modLB_s12 mkMat2
      simp [Matrix.mul_apply, Matrix.transpose_apply, Matrix.smul_apply, Matrix.add_apply,
        Fin.sum_univ_two, smul_eq_mul]
      norm_num
  have hNormAB : 8191 / 50 < frobOfMat2 symMod1_AB_s12 := by
    unfold frobOfMat2
    refine lt_sqrt_of_sq_lt_nonneg (by norm_num) ?_
    unfold trace2 symMod1_AB_s12 modRAB_s12 modLAB_s12 mkMat2
    simp [Matrix.mul_apply, Matrix.transpose_apply, Matrix.smul_apply, Matrix.add_apply,
      Fin.sum_univ_two, smul_eq_mul]
    norm_num
  exact ⟨hRA, hLA, hRB, hLB, hRAB, hLAB, by linarith⟩

/-! ## 5. Above-Diagonal Finite Schatten-`12` Counterexample at `(p, r) = (4, 12)` (`p > 2, r > p`) -/

def matA_s412 : Mat2 := mkMat2 5 0 (-4) 1
def matB_s412 : Mat2 := mkMat2 6 (-3) (-6) (-3)

/-- Finite Schatten-`12` functional `‖|X|_{4,sym}‖_{12} = (Tr((|X|_{4,sym}^4)^3))^{1/12}` defined
directly on the exact Sylvester functional calculus `symModMeanPow2 4 X`. -/
def schatten12Quartic2 (X : Mat2) : ℝ :=
  (trace2 (symModMeanPow2 4 X * symModMeanPow2 4 X * symModMeanPow2 4 X)) ^ (1 / 12 : ℝ)

private lemma rpow_one_twelfth_pow12 {x : ℝ} (hx : 0 < x) :
    (x ^ (1 / 12 : ℝ)) ^ 12 = x := by
  set y : ℝ := x ^ (1 / 12 : ℝ)
  have hy : 0 < y := Real.rpow_pos_of_pos hx (1 / 12 : ℝ)
  have hy2 : y ^ (2 : ℝ) = y ^ 2 := Real.rpow_two y
  have hy4 : y ^ (4 : ℝ) = y ^ 4 := by
    rw [show (4 : ℝ) = (2 : ℝ) + 2 by norm_num, Real.rpow_add hy 2 2, hy2]
    ring
  have hy8 : y ^ (8 : ℝ) = y ^ 8 := by
    rw [show (8 : ℝ) = (4 : ℝ) + 4 by norm_num, Real.rpow_add hy 4 4, hy4]
    ring
  have hy12 : y ^ (12 : ℝ) = y ^ 12 := by
    rw [show (12 : ℝ) = (8 : ℝ) + 4 by norm_num, Real.rpow_add hy 8 4, hy8, hy4]
    ring
  rw [← hy12]
  dsimp [y]
  rw [← Real.rpow_mul (le_of_lt hx) (1 / 12 : ℝ) 12,
    show (1 / 12 : ℝ) * 12 = 1 by norm_num, Real.rpow_one]

private lemma twelfth_root_lt_of_lt_pow12 {x q : ℝ} (hx : 0 < x) (hq : 0 ≤ q)
    (hlt : x < q ^ 12) :
    x ^ (1 / 12 : ℝ) < q := by
  by_contra hnot
  have hle : q ≤ x ^ (1 / 12 : ℝ) := not_lt.mp hnot
  have hp : q ^ 12 ≤ (x ^ (1 / 12 : ℝ)) ^ 12 := pow_le_pow_left₀ hq hle 12
  rw [rpow_one_twelfth_pow12 hx] at hp
  linarith

private lemma lt_twelfth_root_of_pow12_lt {x q : ℝ} (hq : 0 ≤ q)
    (hlt : q ^ 12 < x) :
    q < x ^ (1 / 12 : ℝ) := by
  have hx : 0 < x := lt_of_le_of_lt (pow_nonneg hq 12) hlt
  by_contra hnot
  have hle : x ^ (1 / 12 : ℝ) ≤ q := not_lt.mp hnot
  have hp : (x ^ (1 / 12 : ℝ)) ^ 12 ≤ q ^ 12 :=
    pow_le_pow_left₀ (le_of_lt (Real.rpow_pos_of_pos hx (1 / 12 : ℝ))) hle 12
  rw [rpow_one_twelfth_pow12 hx] at hp
  linarith

/-- **Above-Diagonal `(p = 4, r = 12)` Finite Schatten Counterexample (`p > 2, p < r < ∞`)**:
For `A = [[5, 0], [-4, 1]]` and `B = [[6, -3], [-6, -3]]`, `‖|A|_{4,sym}‖_{12} < 787/125`,
`‖|B|_{4,sym}‖_{12} < 2047/250`, and `1811/125 < ‖|A + B|_{4,sym}‖_{12}` with
`787/125 + 2047/250 = 3621/250 < 3622/250 = 1811/125`, proving that at fixed `p = 4 > 2`,
finite Schatten `r`-norms fail triangle inequality on **both** sides of the diagonal `r = p`
(`r = 1 < 4` and finite `r = 12 > 4`). -/
theorem p4_schatten12_counterexample :
    schatten12Quartic2 matA_s412 < 787 / 125 ∧
    schatten12Quartic2 matB_s412 < 2047 / 250 ∧
    (1811 / 125 : ℝ) < schatten12Quartic2 (matA_s412 + matB_s412) ∧
    schatten12Quartic2 matA_s412 + schatten12Quartic2 matB_s412 <
      schatten12Quartic2 (matA_s412 + matB_s412) := by
  have hTrA : trace2 (S4 matA_s412 * S4 matA_s412 * S4 matA_s412) = 3871146130 := by
    unfold trace2 S4 matA_s412 mkMat2
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.add_apply, Matrix.smul_apply,
      Fin.sum_univ_two, Fin.isValue, ↓reduceIte, show ¬((1 : Fin 2) = 0) by decide, smul_eq_mul]
    norm_num
  have hTrB : trace2 (S4 matB_s412 * S4 matB_s412 * S4 matB_s412) = 90561797928 := by
    unfold trace2 S4 matB_s412 mkMat2
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.add_apply, Matrix.smul_apply,
      Fin.sum_univ_two, Fin.isValue, ↓reduceIte, show ¬((1 : Fin 2) = 0) by decide, smul_eq_mul]
    norm_num
  have hTrAB : trace2 (S4 (matA_s412 + matB_s412) * S4 (matA_s412 + matB_s412) *
      S4 (matA_s412 + matB_s412)) = 85526923731496 := by
    unfold trace2 S4 matA_s412 matB_s412 mkMat2
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.add_apply, Matrix.smul_apply,
      Fin.sum_univ_two, Fin.isValue, ↓reduceIte, show ¬((1 : Fin 2) = 0) by decide, smul_eq_mul]
    norm_num
  have hA : schatten12Quartic2 matA_s412 < 787 / 125 := by
    unfold schatten12Quartic2
    rw [symModMeanPow2_four_eq_S4, hTrA]
    exact twelfth_root_lt_of_lt_pow12 (by norm_num) (by norm_num) (by norm_num)
  have hB : schatten12Quartic2 matB_s412 < 2047 / 250 := by
    unfold schatten12Quartic2
    rw [symModMeanPow2_four_eq_S4, hTrB]
    exact twelfth_root_lt_of_lt_pow12 (by norm_num) (by norm_num) (by norm_num)
  have hAB : (1811 / 125 : ℝ) < schatten12Quartic2 (matA_s412 + matB_s412) := by
    unfold schatten12Quartic2
    rw [symModMeanPow2_four_eq_S4, hTrAB]
    exact lt_twelfth_root_of_pow12_lt (by norm_num) (by norm_num)
  exact ⟨hA, hB, hAB, by linarith⟩

end SymmetricModulusNorms
