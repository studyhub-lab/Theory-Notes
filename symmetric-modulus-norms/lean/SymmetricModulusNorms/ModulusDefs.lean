import Mathlib.Data.Real.Basic
import Mathlib.Data.Real.Sqrt
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Matrix.Basic
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic

/-!
# Core Definitions & `2 × 2` Spectral Functional Calculus (`03-symmetric-modulus-norms`)

Formalizes:
1. `2 × 2` real matrix operations, the quartic symmetric modulus operator
   `S_4(X) = ((Xᵀ X)² + (X Xᵀ)²) / 2`, and exact closed-form `2 × 2` symmetric eigenvalues
   `symEigMax2` and `symEigMin2`.
2. Exact Sylvester spectral functional calculus `psdPow2 r S` (`S^r` for symmetric PSD `2 × 2`
   matrices `S`), the power-mean symmetric modulus `p`-th power
   `symModMeanPow2 p X = (|X|^p + |Xᵀ|^p) / 2`, and the genuine operator-norm functional
   `symModOpNorm2 p X = ‖|X|_{p,sym}‖_∞ = (λ_max((|X|^p + |Xᵀ|^p)/2))^{1/p}`.
3. Exact consistency `symModMeanPow2 4 X = S4 X`, `2`-homogeneity
   `symModOpNorm2 p (X + X) = 2 * symModOpNorm2 p X`, diagonal `p = 1` trace-norm subadditivity
   `symModTraceNorm2_p1_diag_triangle` (`‖|X|_{1,sym}‖_1 = ‖X‖_1`, certifying that NOT every
   symmetric norm fails when `p ≠ 2`), and direct-sum zero-padding `padMat2` into `M_{2+r}(ℝ)`.
-/

noncomputable section

open scoped BigOperators

namespace SymmetricModulusNorms

abbrev Mat2 := Matrix (Fin 2) (Fin 2) ℝ

/-- Direct `2 × 2` matrix constructor avoiding `Matrix.vecHead`/`Matrix.vecTail` terms. -/
def mkMat2 (a b c d : ℝ) : Mat2 :=
  fun i j => if i = 0 then (if j = 0 then a else b) else (if j = 0 then c else d)

/-- Direct `2`-vector constructor avoiding `Matrix.vecCons` terms. -/
def mkVec2 (a b : ℝ) : Fin 2 → ℝ :=
  fun i => if i = 0 then a else b

def vecDot2 (u v : Fin 2 → ℝ) : ℝ :=
  u 0 * v 0 + u 1 * v 1

def normSq2 (u : Fin 2 → ℝ) : ℝ :=
  u 0 ^ 2 + u 1 ^ 2

def quadForm2 (S : Mat2) (u : Fin 2 → ℝ) : ℝ :=
  u 0 * (S 0 0 * u 0 + S 0 1 * u 1) + u 1 * (S 1 0 * u 0 + S 1 1 * u 1)

def trace2 (S : Mat2) : ℝ :=
  S 0 0 + S 1 1

def det2 (S : Mat2) : ℝ :=
  S 0 0 * S 1 1 - S 0 1 * S 1 0

/-- Exact quartic symmetric modulus matrix `S_4(X) = |X|_{4,sym}^4 = ((Xᵀ X)² + (X Xᵀ)²) / 2`. -/
def S4 (X : Mat2) : Mat2 :=
  let XTX := X.transpose * X
  let XXT := X * X.transpose
  (1 / 2 : ℝ) • (XTX * XTX + XXT * XXT)

/-- Discriminant `(S₀₀ - S₁₁)² + 4 S₀₁² ≥ 0` of a symmetric `2 × 2` matrix. -/
def symDisc2 (S : Mat2) : ℝ :=
  (S 0 0 - S 1 1) ^ 2 + 4 * (S 0 1) ^ 2

lemma symDisc2_nonneg (S : Mat2) : 0 ≤ symDisc2 S := by
  unfold symDisc2; positivity

/-- Closed-form maximum eigenvalue `(S₀₀ + S₁₁ + √((S₀₀ - S₁₁)² + 4 S₀₁²)) / 2`. -/
def symEigMax2 (S : Mat2) : ℝ :=
  (S 0 0 + S 1 1 + Real.sqrt (symDisc2 S)) / 2

/-- Closed-form minimum eigenvalue `(S₀₀ + S₁₁ - √((S₀₀ - S₁₁)² + 4 S₀₁²)) / 2`. -/
def symEigMin2 (S : Mat2) : ℝ :=
  (S 0 0 + S 1 1 - Real.sqrt (symDisc2 S)) / 2

/-- Exact Sylvester spectral power `S^r` of a symmetric `2 × 2` matrix `S`:
when `√(symDisc2 S) = 0`, `S = λ I₂` and `S^r = λ^r I₂`; otherwise
`S^r = ((λ₁^r - λ₂^r) / √Δ) S + ((λ₁ λ₂^r - λ₂ λ₁^r) / √Δ) I₂`. -/
def psdPow2 (r : ℝ) (S : Mat2) : Mat2 :=
  let R := Real.sqrt (symDisc2 S)
  let lam1 := symEigMax2 S
  let lam2 := symEigMin2 S
  if R = 0 then
    (((S 0 0 + S 1 1) / 2) ^ r) • (1 : Mat2)
  else
    (((lam1 ^ r - lam2 ^ r) / R) • S) +
      (((lam1 * (lam2 ^ r) - lam2 * (lam1 ^ r)) / R) • (1 : Mat2))

/-- Power-mean symmetric modulus `p`-th power `(|X|^p + |Xᵀ|^p) / 2` on `M_2(ℝ)`,
since `|X|^p = (Xᵀ X)^{p/2}` and `|Xᵀ|^p = (X Xᵀ)^{p/2}`. -/
def symModMeanPow2 (p : ℝ) (X : Mat2) : Mat2 :=
  (1 / 2 : ℝ) • (psdPow2 (p / 2) (X.transpose * X) + psdPow2 (p / 2) (X * X.transpose))

/-- Genuine symmetric `p`-modulus spectral norm `‖|X|_{p,sym}‖_∞` on `M_2(ℝ)`. -/
def symModOpNorm2 (p : ℝ) (X : Mat2) : ℝ :=
  (symEigMax2 (symModMeanPow2 p X)) ^ (1 / p)

/-- Exact spectral norm `‖|X|_{4,sym}‖_∞ = (λ_max(S_4(X)))^{1/4}`. -/
def quarticSymOpNorm (X : Mat2) : ℝ :=
  Real.sqrt (Real.sqrt (symEigMax2 (S4 X)))

/-- Exact trace norm `‖|X|_{4,sym}‖_1 = (λ_max(S_4(X)))^{1/4} + (λ_min(S_4(X)))^{1/4}`. -/
def quarticSymTraceNorm (X : Mat2) : ℝ :=
  Real.sqrt (Real.sqrt (symEigMax2 (S4 X))) + Real.sqrt (Real.sqrt (symEigMin2 (S4 X)))

/-- Exact predicate certifying that `M` is the positive semidefinite modulus `|X| = (Xᵀ X)^{1/2}`. -/
def IsMatrixModulus2 (X M : Mat2) : Prop :=
  M.transpose = M ∧ (∀ u : Fin 2 → ℝ, 0 ≤ quadForm2 M u) ∧ M * M = X.transpose * X

lemma S4_symm (X : Mat2) : (S4 X) 0 1 = (S4 X) 1 0 := by
  unfold S4
  simp [Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_two,
    Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
  ring

/-- Consistency of `psdPow2` at `r = 2` with ordinary matrix squaring `S * S`. -/
theorem psdPow2_two_eq_sq (S : Mat2) (hSym : S 0 1 = S 1 0) :
    psdPow2 2 S = S * S := by
  unfold psdPow2
  set R : ℝ := Real.sqrt (symDisc2 S)
  by_cases hR : R = 0
  · rw [if_pos hR]
    have hDisc0 : symDisc2 S = 0 := by
      have hsq : R ^ 2 = symDisc2 S := Real.sq_sqrt (symDisc2_nonneg S)
      rw [hR] at hsq; linarith
    unfold symDisc2 at hDisc0
    have hdiag : S 0 0 = S 1 1 := by
      have : (S 0 0 - S 1 1) ^ 2 = 0 := by nlinarith [sq_nonneg (S 0 0 - S 1 1), sq_nonneg (S 0 1)]
      linarith [sq_eq_zero_iff.mp this]
    have hoff0 : S 0 1 = 0 := by
      have : (S 0 1) ^ 2 = 0 := by nlinarith [sq_nonneg (S 0 0 - S 1 1), sq_nonneg (S 0 1)]
      exact sq_eq_zero_iff.mp this
    have hoff1 : S 1 0 = 0 := by linarith
    rw [Real.rpow_two]
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Fin.sum_univ_two, Matrix.smul_apply,
        smul_eq_mul, hdiag, hoff0, hoff1] <;> ring
  · rw [if_neg hR]
    have hR_sq : R ^ 2 = (S 0 0 - S 1 1) ^ 2 + 4 * (S 0 1) ^ 2 := by
      simpa [R, symDisc2] using Real.sq_sqrt (symDisc2_nonneg S)
    rw [Real.rpow_two, Real.rpow_two]
    have hc1 : ((symEigMax2 S) ^ 2 - (symEigMin2 S) ^ 2) / R = S 0 0 + S 1 1 := by
      unfold symEigMax2 symEigMin2
      change (((S 0 0 + S 1 1 + R) / 2) ^ 2 - ((S 0 0 + S 1 1 - R) / 2) ^ 2) / R = S 0 0 + S 1 1
      field_simp [hR]; ring
    have hc0 : (symEigMax2 S * (symEigMin2 S) ^ 2 - symEigMin2 S * (symEigMax2 S) ^ 2) / R =
        -(S 0 0 * S 1 1 - (S 0 1) ^ 2) := by
      unfold symEigMax2 symEigMin2
      change ((S 0 0 + S 1 1 + R) / 2 * ((S 0 0 + S 1 1 - R) / 2) ^ 2 -
        (S 0 0 + S 1 1 - R) / 2 * ((S 0 0 + S 1 1 + R) / 2) ^ 2) / R =
        -(S 0 0 * S 1 1 - (S 0 1) ^ 2)
      rw [div_eq_iff hR]
      linear_combination (R / 4) * hR_sq
    rw [hc1, hc0]
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Fin.sum_univ_two, Matrix.add_apply, Matrix.smul_apply,
        smul_eq_mul, ← hSym] <;> ring

/-- Exact identity `symModMeanPow2 4 X = S4 X` for all `X ∈ M_2(ℝ)`. -/
theorem symModMeanPow2_four_eq_S4 (X : Mat2) :
    symModMeanPow2 4 X = S4 X := by
  unfold symModMeanPow2 S4
  rw [show (4 : ℝ) / 2 = 2 by norm_num]
  have h1 : (X.transpose * X) 0 1 = (X.transpose * X) 1 0 := by
    simp [Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_two]; ring
  have h2 : (X * X.transpose) 0 1 = (X * X.transpose) 1 0 := by
    simp [Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_two]; ring
  rw [psdPow2_two_eq_sq _ h1, psdPow2_two_eq_sq _ h2]

lemma symEigMin2_gram_nonneg (X : Mat2) :
    0 ≤ symEigMin2 (X.transpose * X) ∧ 0 ≤ symEigMax2 (X.transpose * X) := by
  set S := X.transpose * X
  have htr_nn : 0 ≤ S 0 0 + S 1 1 := by
    dsimp only [S]
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_two]
    nlinarith [mul_self_nonneg (X 0 0), mul_self_nonneg (X 1 0), mul_self_nonneg (X 0 1), mul_self_nonneg (X 1 1)]
  have hdiff : (S 0 0 + S 1 1) ^ 2 - symDisc2 S = 4 * (X 0 0 * X 1 1 - X 0 1 * X 1 0) ^ 2 := by
    unfold symDisc2
    simp only [S, Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_two]
    ring
  have hR_le : Real.sqrt (symDisc2 S) ≤ S 0 0 + S 1 1 := by
    calc Real.sqrt (symDisc2 S)
        ≤ Real.sqrt ((S 0 0 + S 1 1) ^ 2) := Real.sqrt_le_sqrt (by nlinarith [sq_nonneg (X 0 0 * X 1 1 - X 0 1 * X 1 0), hdiff])
      _ = S 0 0 + S 1 1 := Real.sqrt_sq htr_nn
  unfold symEigMin2 symEigMax2
  exact ⟨by linarith, by linarith [Real.sqrt_nonneg (symDisc2 S)]⟩

lemma psdPow2_smul_pos {c r : ℝ} (hc : 0 < c) {S : Mat2}
    (hmin : 0 ≤ symEigMin2 S) (hmax : 0 ≤ symEigMax2 S) :
    psdPow2 r (c • S) = (c ^ r) • psdPow2 r S := by
  have hc_nn : 0 ≤ c := le_of_lt hc
  have hc_ne : c ≠ 0 := ne_of_gt hc
  have hdisc : symDisc2 (c • S) = c ^ 2 * symDisc2 S := by
    unfold symDisc2; simp [Matrix.smul_apply, smul_eq_mul]; ring
  have hR : Real.sqrt (symDisc2 (c • S)) = c * Real.sqrt (symDisc2 S) := by
    rw [hdisc, Real.sqrt_mul (sq_nonneg c), Real.sqrt_sq hc_nn]
  have hemax : symEigMax2 (c • S) = c * symEigMax2 S := by
    unfold symEigMax2; rw [hR]; simp [Matrix.smul_apply, smul_eq_mul]; ring
  have hemin : symEigMin2 (c • S) = c * symEigMin2 S := by
    unfold symEigMin2; rw [hR]; simp [Matrix.smul_apply, smul_eq_mul]; ring
  unfold psdPow2
  rw [hR, hemax, hemin]
  by_cases hR0 : Real.sqrt (symDisc2 S) = 0
  · have hcR0 : c * Real.sqrt (symDisc2 S) = 0 := by rw [hR0, mul_zero]
    rw [if_pos hcR0, if_pos hR0]
    have htr_nn : 0 ≤ (S 0 0 + S 1 1) / 2 := by
      unfold symEigMin2 at hmin; rw [hR0] at hmin; linarith
    have havg : ((c • S) 0 0 + (c • S) 1 1) / 2 = c * ((S 0 0 + S 1 1) / 2) := by
      simp [Matrix.smul_apply, smul_eq_mul]; ring
    rw [havg, Real.mul_rpow hc_nn htr_nn, smul_smul]
  · have hcR_ne : c * Real.sqrt (symDisc2 S) ≠ 0 := mul_ne_zero hc_ne hR0
    rw [if_neg hcR_ne, if_neg hR0]
    rw [Real.mul_rpow hc_nn hmax, Real.mul_rpow hc_nn hmin]
    set R0 := Real.sqrt (symDisc2 S)
    ext i j
    simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
    field_simp [hc_ne, hR0]; try ring

lemma psdPow2_trace_nonneg {r : ℝ} {S : Mat2}
    (hmin : 0 ≤ symEigMin2 S) (hmax : 0 ≤ symEigMax2 S) :
    0 ≤ symEigMax2 S ^ r + symEigMin2 S ^ r ∧
    trace2 (psdPow2 r S) =
      if Real.sqrt (symDisc2 S) = 0 then 2 * (((S 0 0 + S 1 1) / 2) ^ r)
      else symEigMax2 S ^ r + symEigMin2 S ^ r := by
  refine ⟨add_nonneg (Real.rpow_nonneg hmax r) (Real.rpow_nonneg hmin r), ?_⟩
  by_cases hR : Real.sqrt (symDisc2 S) = 0
  · rw [if_pos hR]
    unfold psdPow2 trace2
    dsimp only
    rw [if_pos hR]
    simp only [Matrix.smul_apply, Matrix.one_apply, ↓reduceIte, smul_eq_mul]
    ring
  · rw [if_neg hR]
    unfold psdPow2 trace2
    dsimp only
    rw [if_neg hR]
    simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply, ↓reduceIte, smul_eq_mul]
    unfold symEigMax2 symEigMin2
    field_simp [hR]
    ring

/-- Exact `2`-homogeneity `symModOpNorm2 p (X + X) = 2 * symModOpNorm2 p X` for all `p ≥ 1`. -/
theorem symModOpNorm2_add_self {p : ℝ} (hp : 1 ≤ p) (X : Mat2) :
    symModOpNorm2 p (X + X) = 2 * symModOpNorm2 p X := by
  have hp_pos : 0 < p := lt_of_lt_of_le (by norm_num) hp
  have hp_ne : p ≠ 0 := ne_of_gt hp_pos
  have h1 : (X + X).transpose * (X + X) = (4 : ℝ) • (X.transpose * X) := by
    ext i j; simp [Matrix.mul_apply, Matrix.transpose_apply, Matrix.add_apply,
      Matrix.smul_apply, Fin.sum_univ_two, smul_eq_mul]; ring
  have h2 : (X + X) * (X + X).transpose = (4 : ℝ) • (X * X.transpose) := by
    ext i j; simp [Matrix.mul_apply, Matrix.transpose_apply, Matrix.add_apply,
      Matrix.smul_apply, Fin.sum_univ_two, smul_eq_mul]; ring
  have hg1 := symEigMin2_gram_nonneg X
  have hg2 := symEigMin2_gram_nonneg X.transpose
  rw [Matrix.transpose_transpose] at hg2
  have hMean : symModMeanPow2 p (X + X) = ((4 : ℝ) ^ (p / 2)) • symModMeanPow2 p X := by
    unfold symModMeanPow2
    rw [h1, h2, psdPow2_smul_pos (by norm_num) hg1.1 hg1.2,
      psdPow2_smul_pos (by norm_num) hg2.1 hg2.2]
    ext i j; simp [Matrix.smul_apply, Matrix.add_apply, smul_eq_mul]; ring
  have hc_pos : 0 < (4 : ℝ) ^ (p / 2) := Real.rpow_pos_of_pos (by norm_num) _
  have hc_nn : 0 ≤ (4 : ℝ) ^ (p / 2) := le_of_lt hc_pos
  have hemax_scale : ∀ (c : ℝ) (M : Mat2), 0 ≤ c → symEigMax2 (c • M) = c * symEigMax2 M := by
    intro c M hc
    have hd : symDisc2 (c • M) = c ^ 2 * symDisc2 M := by
      unfold symDisc2; simp [Matrix.smul_apply, smul_eq_mul]; ring
    unfold symEigMax2
    rw [hd, Real.sqrt_mul (sq_nonneg c), Real.sqrt_sq hc]
    simp [Matrix.smul_apply, smul_eq_mul]; ring
  have htr_M_nn : 0 ≤ (symModMeanPow2 p X) 0 0 + (symModMeanPow2 p X) 1 1 := by
    have ht1 := psdPow2_trace_nonneg (r := p / 2) hg1.1 hg1.2
    have ht2 := psdPow2_trace_nonneg (r := p / 2) hg2.1 hg2.2
    have htr1_nn : 0 ≤ trace2 (psdPow2 (p / 2) (X.transpose * X)) := by
      rw [ht1.2]
      split_ifs with hR0
      · have h0 : 0 ≤ ((X.transpose * X) 0 0 + (X.transpose * X) 1 1) / 2 := by
          have hg1_min := hg1.1
          unfold symEigMin2 at hg1_min
          rw [hR0] at hg1_min
          linarith
        exact mul_nonneg (by norm_num) (Real.rpow_nonneg h0 _)
      · exact ht1.1
    have htr2_nn : 0 ≤ trace2 (psdPow2 (p / 2) (X * X.transpose)) := by
      rw [ht2.2]
      split_ifs with hR0
      · have h0 : 0 ≤ ((X * X.transpose) 0 0 + (X * X.transpose) 1 1) / 2 := by
          have hg2_min := hg2.1
          unfold symEigMin2 at hg2_min
          rw [hR0] at hg2_min
          linarith
        exact mul_nonneg (by norm_num) (Real.rpow_nonneg h0 _)
      · exact ht2.1
    unfold symModMeanPow2 trace2 at *
    simp only [Matrix.smul_apply, Matrix.add_apply, smul_eq_mul]
    linarith
  have hEigM_nn : 0 ≤ symEigMax2 (symModMeanPow2 p X) := by
    unfold symEigMax2
    linarith [Real.sqrt_nonneg (symDisc2 (symModMeanPow2 p X)), htr_M_nn]
  unfold symModOpNorm2
  rw [hMean, hemax_scale _ _ hc_nn, Real.mul_rpow hc_nn hEigM_nn]
  have h4_eq : ((4 : ℝ) ^ (p / 2)) ^ (1 / p) = 2 := by
    rw [← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 4)]
    have hexp : (p / 2) * (1 / p) = (1 / 2 : ℝ) := by field_simp [hp_ne]
    rw [hexp, ← Real.sqrt_eq_rpow]
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  rw [h4_eq]

/-- Universal Rayleigh-quotient lower bound: for any symmetric `2 × 2` matrix `S` and `u ∈ ℝ²`,
`quadForm2 S u ≤ symEigMax2 S * normSq2 u`. -/
theorem quadForm2_le_symEigMax2 (S : Mat2) (hSym : S 0 1 = S 1 0) (u : Fin 2 → ℝ) :
    quadForm2 S u ≤ symEigMax2 S * normSq2 u := by
  unfold quadForm2 symEigMax2 normSq2 symDisc2
  rw [← hSym]
  set d : ℝ := S 0 0 - S 1 1
  set b : ℝ := S 0 1
  set R : ℝ := Real.sqrt (d ^ 2 + 4 * b ^ 2)
  have hR_nn : 0 ≤ R := Real.sqrt_nonneg _
  have hR_sq : R ^ 2 = d ^ 2 + 4 * b ^ 2 := Real.sq_sqrt (by positivity)
  have hDiff :
      2 * (((S 0 0 + S 1 1 + R) / 2) * (u 0 ^ 2 + u 1 ^ 2) -
        (u 0 * (S 0 0 * u 0 + b * u 1) + u 1 * (b * u 0 + S 1 1 * u 1))) =
      R * (u 0 ^ 2 + u 1 ^ 2) - (d * (u 0 ^ 2 - u 1 ^ 2) + 4 * b * u 0 * u 1) := by
    dsimp [d]; ring
  have hIdent :
      (R * (u 0 ^ 2 + u 1 ^ 2)) ^ 2 - (d * (u 0 ^ 2 - u 1 ^ 2) + 4 * b * u 0 * u 1) ^ 2 =
      (2 * b * (u 0 ^ 2 - u 1 ^ 2) - 2 * d * u 0 * u 1) ^ 2 := by
    calc (R * (u 0 ^ 2 + u 1 ^ 2)) ^ 2 - (d * (u 0 ^ 2 - u 1 ^ 2) + 4 * b * u 0 * u 1) ^ 2
        = R ^ 2 * (u 0 ^ 2 + u 1 ^ 2) ^ 2 - (d * (u 0 ^ 2 - u 1 ^ 2) + 4 * b * u 0 * u 1) ^ 2 := by ring
      _ = (d ^ 2 + 4 * b ^ 2) * (u 0 ^ 2 + u 1 ^ 2) ^ 2 -
            (d * (u 0 ^ 2 - u 1 ^ 2) + 4 * b * u 0 * u 1) ^ 2 := by rw [hR_sq]
      _ = (2 * b * (u 0 ^ 2 - u 1 ^ 2) - 2 * d * u 0 * u 1) ^ 2 := by ring
  have hSqLe : (d * (u 0 ^ 2 - u 1 ^ 2) + 4 * b * u 0 * u 1) ^ 2 ≤ (R * (u 0 ^ 2 + u 1 ^ 2)) ^ 2 := by
    nlinarith [sq_nonneg (2 * b * (u 0 ^ 2 - u 1 ^ 2) - 2 * d * u 0 * u 1), hIdent]
  have hRnorm_nn : 0 ≤ R * (u 0 ^ 2 + u 1 ^ 2) := mul_nonneg hR_nn (by positivity)
  have hAbsLe : d * (u 0 ^ 2 - u 1 ^ 2) + 4 * b * u 0 * u 1 ≤ R * (u 0 ^ 2 + u 1 ^ 2) := by
    nlinarith [sq_nonneg (R * (u 0 ^ 2 + u 1 ^ 2) - (d * (u 0 ^ 2 - u 1 ^ 2) + 4 * b * u 0 * u 1))]
  linarith

lemma fourth_root_lt_of_lt_pow4 {x q : ℝ} (hq : 0 < q) (hlt : x < q ^ 4) :
    Real.sqrt (Real.sqrt x) < q := by
  have hq_nn : 0 ≤ q := le_of_lt hq
  have hq2_nn : 0 ≤ q ^ 2 := sq_nonneg q
  have hlt1 : Real.sqrt x < q ^ 2 := by
    by_cases hx : 0 ≤ x
    · calc Real.sqrt x < Real.sqrt (q ^ 4) := Real.sqrt_lt_sqrt hx hlt
        _ = Real.sqrt ((q ^ 2) ^ 2) := by ring_nf
        _ = q ^ 2 := Real.sqrt_sq hq2_nn
    · rw [Real.sqrt_eq_zero_of_nonpos (le_of_not_ge hx)]
      exact sq_pos_of_pos hq
  calc Real.sqrt (Real.sqrt x) < Real.sqrt (q ^ 2) := Real.sqrt_lt_sqrt (Real.sqrt_nonneg x) hlt1
    _ = q := Real.sqrt_sq hq_nn

lemma lt_fourth_root_of_pow4_lt {x q : ℝ} (hq : 0 ≤ q) (hlt : q ^ 4 < x) :
    q < Real.sqrt (Real.sqrt x) := by
  have _ := hq
  have h1 : q ^ 2 < Real.sqrt x := by
    refine Real.lt_sqrt_of_sq_lt ?_
    calc (q ^ 2) ^ 2 = q ^ 4 := by ring
      _ < x := hlt
  exact Real.lt_sqrt_of_sq_lt h1

/-- Diagonal `2 × 2` real matrix `diag(a, c)`. -/
def diagMat2 (a c : ℝ) : Mat2 :=
  !![a, 0; 0, c]

lemma diagMat2_transpose (a c : ℝ) : (diagMat2 a c).transpose = diagMat2 a c := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [diagMat2, Matrix.transpose_apply]

lemma diagMat2_add (a c b d : ℝ) :
    diagMat2 a c + diagMat2 b d = diagMat2 (a + b) (c + d) := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [diagMat2, Matrix.add_apply]

/-- Quantifier-discipline theorem at `p = 1`: on diagonal `2 × 2` matrices `A = diag(a, c)` and
`B = diag(b, d)`, the PSD moduli are `diag(|a|, |c|)` and `diag(|b|, |d|)`, and the `p = 1`
symmetric-modulus trace norm satisfies
`‖|A + B|_{1,sym}‖_1 = |a + b| + |c + d| ≤ (|a| + |c|) + (|b| + |d|) = ‖|A|_{1,sym}‖_1 + ‖|B|_{1,sym}‖_1`,
reflecting the general identity `‖|X|_{1,sym}‖_1 = Tr((|X| + |X^*|)/2) = ‖X‖_1` (not every
symmetric norm fails when `p ≠ 2`). -/
theorem symModTraceNorm2_p1_diag_triangle (a b c d : ℝ) :
    IsMatrixModulus2 (diagMat2 a c) (diagMat2 |a| |c|) ∧
    IsMatrixModulus2 (diagMat2 b d) (diagMat2 |b| |d|) ∧
    IsMatrixModulus2 (diagMat2 a c + diagMat2 b d) (diagMat2 |a + b| |c + d|) ∧
    trace2 ((1 / 2 : ℝ) • (diagMat2 |a + b| |c + d| + diagMat2 |a + b| |c + d|)) =
      |a + b| + |c + d| ∧
    |a + b| + |c + d| ≤ (|a| + |c|) + (|b| + |d|) := by
  have hMod : ∀ x y : ℝ, IsMatrixModulus2 (diagMat2 x y) (diagMat2 |x| |y|) := by
    intro x y
    refine ⟨diagMat2_transpose |x| |y|, fun u => ?_, ?_⟩
    · unfold quadForm2 diagMat2
      simp only [Fin.isValue, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_fin_one]
      have hq : u 0 * (|x| * u 0 + 0 * u 1) + u 1 * (0 * u 0 + |y| * u 1) =
          |x| * (u 0) ^ 2 + |y| * (u 1) ^ 2 := by ring
      rw [hq]
      exact add_nonneg (mul_nonneg (abs_nonneg x) (sq_nonneg (u 0)))
        (mul_nonneg (abs_nonneg y) (sq_nonneg (u 1)))
    · have hx2 : |x| * |x| = x * x := by
        calc |x| * |x| = |x| ^ 2 := by ring
          _ = x ^ 2 := sq_abs x
          _ = x * x := by ring
      have hy2 : |y| * |y| = y * y := by
        calc |y| * |y| = |y| ^ 2 := by ring
          _ = y ^ 2 := sq_abs y
          _ = y * y := by ring
      ext i j; fin_cases i <;> fin_cases j <;>
        simp [diagMat2, Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_two, hx2, hy2]
  have hTr : trace2 ((1 / 2 : ℝ) • (diagMat2 |a + b| |c + d| + diagMat2 |a + b| |c + d|)) =
      |a + b| + |c + d| := by
    unfold trace2 diagMat2
    simp only [Fin.isValue, Matrix.smul_apply, Matrix.add_apply, Matrix.of_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, smul_eq_mul]
    ring
  have ha := abs_le.mp (le_refl |a|)
  have hb := abs_le.mp (le_refl |b|)
  have hc := abs_le.mp (le_refl |c|)
  have hd := abs_le.mp (le_refl |d|)
  have hab : |a + b| ≤ |a| + |b| :=
    abs_le.mpr ⟨by linarith [ha.1, hb.1], by linarith [ha.2, hb.2]⟩
  have hcd : |c + d| ≤ |c| + |d| :=
    abs_le.mpr ⟨by linarith [hc.1, hd.1], by linarith [hc.2, hd.2]⟩
  refine ⟨hMod a c, hMod b d, ?_, hTr, by linarith [hab, hcd]⟩
  rw [diagMat2_add]
  exact hMod (a + b) (c + d)

def padMat2 (r : ℕ) (X : Mat2) : Matrix (Fin (2 + r)) (Fin (2 + r)) ℝ :=
  Matrix.of fun i j =>
    if hi : (i : ℕ) < 2 then
      if hj : (j : ℕ) < 2 then X ⟨i, hi⟩ ⟨j, hj⟩ else 0
    else 0

theorem padMat2_add (r : ℕ) (A B : Mat2) :
    padMat2 r (A + B) = padMat2 r A + padMat2 r B := by
  ext i j
  unfold padMat2
  simp only [Matrix.of_apply, Matrix.add_apply]
  split_ifs <;> ring

theorem padMat2_transpose (r : ℕ) (X : Mat2) :
    (padMat2 r X).transpose = padMat2 r X.transpose := by
  ext i j
  unfold padMat2
  simp only [Matrix.transpose_apply, Matrix.of_apply]
  by_cases hi : (i : ℕ) < 2 <;> by_cases hj : (j : ℕ) < 2 <;> simp [hi, hj]

end SymmetricModulusNorms
