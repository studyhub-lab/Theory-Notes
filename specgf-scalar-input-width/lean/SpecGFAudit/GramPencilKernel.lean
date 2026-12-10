import SpecGFAudit.RelativeBlockCusp
import Mathlib.Algebra.Polynomial.Coeff
noncomputable section
open scoped BigOperators
namespace SpecGFAudit.GramPencil
variable {k : ℕ}
abbrev S (k : ℕ) := MvPolynomial (Fin k) ℝ
abbrev T (k : ℕ) := Polynomial (S k)
def field (W : Fin k→S k) (q : S k) : S k := ∑ i,W i*MvPolynomial.pderiv i q
def euler (q : S k) := field MvPolynomial.X q
theorem euler_coeff (q : S k) (α : Fin k→₀ℕ) :
    MvPolynomial.coeff α (euler q)= (∑ i,(α i:ℝ))*MvPolynomial.coeff α q := by
  classical
  induction q using MvPolynomial.induction_on' with
  | monomial m c =>
    simp only [euler,field,MvPolynomial.X_mul_pderiv_monomial,MvPolynomial.coeff_sum,
      MvPolynomial.coeff_smul,MvPolynomial.coeff_monomial]
    by_cases h : m=α
    · subst m; simp [nsmul_eq_mul,Finset.sum_mul]
    · simp [h]
  | add p q hp hq =>
    unfold euler field at *
    simp only [map_add,mul_add,Finset.sum_add_distrib,MvPolynomial.coeff_add,hp,hq]
theorem eq_constant_of_euler_zero (q : S k) (hz : euler q=0) :
    q=MvPolynomial.C (MvPolynomial.coeff 0 q) := by
  classical
  ext α
  by_cases ha : α=0
  · subst α; simp
  have hn : ∃ i,α i≠0 := by by_contra! h; apply ha; ext i; simpa using h i
  obtain ⟨i,hi⟩:=hn
  have hh : 0<∑ j,(α j:ℝ) :=
    lt_of_lt_of_le (show (0:ℝ)<(α i:ℝ) from Nat.cast_pos.mpr (Nat.pos_of_ne_zero hi)) (Finset.single_le_sum (f:=fun j=>(α j:ℝ))
      (fun j _=>Nat.cast_nonneg _) (Finset.mem_univ i))
  have hc:=euler_coeff q α
  rw [hz,MvPolynomial.coeff_zero] at hc
  rw [MvPolynomial.coeff_C,if_neg (Ne.symm ha)]
  exact (mul_eq_zero.mp hc.symm).resolve_left hh.ne'

/-- Coefficientwise true partial derivative (no imported differential-algebra assumptions). -/
def dp (i : Fin k) (q : T k) : T k := .ofFinsupp (q.toFinsupp.mapRange (MvPolynomial.pderiv i) (map_zero _))
@[simp] theorem dp_coeff (i : Fin k) (q : T k) (j : ℕ) :
  (dp i q).coeff j=MvPolynomial.pderiv i (q.coeff j) := rfl

/-- (t²x+tW₁(x)+W₀(x))·∇ₓq; the W's can even be nonlinear polynomial fields. -/
def pencil (W0 W1 : Fin k→S k) (q : T k) : T k :=
  ∑ i, (Polynomial.X^2 * (Polynomial.C (MvPolynomial.X i) * dp i q)+
       Polynomial.X*(Polynomial.C (W1 i) * dp i q)+Polynomial.C (W0 i) * dp i q)
theorem pencil_coeff (W0 W1 : Fin k→S k) (q : T k) (j : ℕ) :
    (pencil W0 W1 q).coeff (j+2)=euler (q.coeff j)+field W1 (q.coeff (j+1))+field W0 (q.coeff (j+2)) := by
  simp only [pencil,euler,field,Polynomial.finset_sum_coeff,Polynomial.coeff_add,Polynomial.coeff_X_pow_mul,
    Polynomial.coeff_X_mul,Polynomial.coeff_C_mul,dp_coeff,Finset.sum_add_distrib]
private theorem field_const (W : Fin k→S k) (c : ℝ) : field W (MvPolynomial.C c)=0 := by
  simp [field,MvPolynomial.pderiv_C]

/-- Universal polynomial PDE kernel, all degree bounds: every x-coefficient is constant;
no approximate matrices or numerical full-rank hypotheses. -/
theorem pencil_kernel (W0 W1 : Fin k→S k) (q : T k) (h : pencil W0 W1 q=0) (j : ℕ) :
    q.coeff j=MvPolynomial.C (MvPolynomial.coeff 0 (q.coeff j)) := by
  suffices H : ∀ d b : ℕ,q.natDegree-b=d →
      q.coeff b=MvPolynomial.C (MvPolynomial.coeff 0 (q.coeff b)) from H _ j rfl
  intro d
  induction d using Nat.strong_induction_on with
  | h d ih =>
    intro b hb
    by_cases ht : q.natDegree<b
    · simp [Polynomial.coeff_eq_zero_of_natDegree_lt ht]
    have nxt (v : ℕ) (hv : b<v) : q.coeff v=MvPolynomial.C (MvPolynomial.coeff 0 (q.coeff v)) := by
      by_cases htop : q.natDegree<v
      · simp [Polynomial.coeff_eq_zero_of_natDegree_lt htop]
      · exact ih (q.natDegree-v) (by omega) v rfl
    have h1 := nxt (b+1) (by omega)
    have h2 := nxt (b+2) (by omega)
    have H := pencil_coeff W0 W1 q b
    rw [h,Polynomial.coeff_zero] at H
    have z1 : field W1 (q.coeff (b+1))=0 := by conv_lhs => rw [h1]; exact field_const _ _
    have z2 : field W0 (q.coeff (b+2))=0 := by conv_lhs => rw [h2]; exact field_const _ _
    rw [z1,z2,add_zero,add_zero] at H
    exact eq_constant_of_euler_zero _ H.symm

theorem dp_add (i : Fin k) (p q : T k) : dp i (p+q)=dp i p+dp i q := by
  ext j; simp [dp_coeff]
theorem dp_monomial (i : Fin k) (n : ℕ) (a : S k) :
   dp i (Polynomial.monomial n a)=Polynomial.monomial n (MvPolynomial.pderiv i a) := by
  apply Polynomial.ext; intro j; by_cases hj : n=j <;> simp [dp_coeff,Polynomial.coeff_monomial,hj]
theorem dp_mul (i : Fin k) (p q : T k) : dp i (p*q) = dp i p*q+p*dp i q := by
  induction p using Polynomial.induction_on' with
  | add a b ha hb => rw [add_mul,dp_add,dp_add,ha,hb,add_mul,add_mul]; abel
  | monomial m a =>
    induction q using Polynomial.induction_on' with
    | add u v h1 h2 => rw [mul_add,dp_add,dp_add,h1,h2,mul_add,mul_add]; abel
    | monomial n b =>
      simp only [Polynomial.monomial_mul_monomial,dp_monomial,MvPolynomial.pderiv_mul]
      simp [←map_add,smul_eq_mul,mul_comm,mul_left_comm]
@[simp] theorem dp_C (i : Fin k) (a : S k) : dp i (Polynomial.C a)=Polynomial.C (MvPolynomial.pderiv i a) := by
  simpa [←Polynomial.monomial_zero_left] using dp_monomial i 0 a
@[simp] theorem dp_X (i : Fin k) : dp i (Polynomial.X : T k)=0 := by
  rw [←Polynomial.monomial_one_one_eq_X,dp_monomial,MvPolynomial.pderiv_one]; simp
end SpecGFAudit.GramPencil
