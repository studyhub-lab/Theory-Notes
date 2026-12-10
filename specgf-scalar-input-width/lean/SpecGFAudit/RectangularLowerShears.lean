import SpecGFAudit.RectangularOriginalSeparation
import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.Data.Fintype.BigOperators
noncomputable section
open scoped BigOperators
namespace SpecGFAudit.RectangularOriginal
open SpecGFAudit.RelativeBlockCusp
variable {r n : ℕ}
private abbrev E {σ : Type*} (g : σ → Polynomial ℝ) := MvPolynomial.eval₂Hom Polynomial.C g

private theorem eval_curve {σ : Type*} (p : MvPolynomial σ ℝ) (g : σ → Polynomial ℝ) (t : ℝ) :
    (E g p).eval t = MvPolynomial.eval (fun i => (g i).eval t) p := by
  change Polynomial.evalRingHom t (MvPolynomial.eval₂Hom Polynomial.C g p) = _
  rw [MvPolynomial.map_eval₂Hom]
  have hc : (Polynomial.evalRingHom t).comp Polynomial.C = RingHom.id ℝ := by ext x; simp
  rw [hc]; rfl

/-- Algebraic chain rule on actual polynomial curves, no differentiability oracle. -/
private theorem curve_derivative {σ : Type*} [Fintype σ] [DecidableEq σ] (p : MvPolynomial σ ℝ)
    (g : σ → Polynomial ℝ) :
    Polynomial.derivative (E g p) = ∑ i, (g i).derivative * E g (MvPolynomial.pderiv i p) := by
  induction p using MvPolynomial.induction_on with
  | C c => simp [E]
  | add p q hp hq => simp only [map_add,Polynomial.derivative_add, hp,hq,mul_add,Finset.sum_add_distrib]
  | mul_X p j hp =>
    simp only [map_mul, MvPolynomial.eval₂Hom_X', Polynomial.derivative_mul,hp,MvPolynomial.pderiv_mul,
      map_add,mul_add,Finset.sum_add_distrib]
    congr 1
    · rw [Finset.sum_mul]
      apply Finset.sum_congr rfl; intro i _; ring
    · classical
      simp [E,MvPolynomial.pderiv_X,Pi.single_apply,apply_ite,mul_ite,
        mul_comm, eq_comm]


/-- Arbitrary, independently weighted elementary lower row shear, not just the true gradient. -/
def bshift (a : A r) (b : B n r) (c : Target n) (t : ℝ) : B n r :=
  fun ji => b ji+t*(c ji.1*a ji.2)
private def line (a : A r) (b : B n r) (c : Target n) : (Fin r ⊕ Fin n×Fin r) → Polynomial ℝ :=
  Sum.elim (fun i => Polynomial.C (a i))
    (fun ji => Polynomial.C (b ji) + Polynomial.X*Polynomial.C (c ji.1*a ji.2))

private theorem eval_line (p : RP n r) (a : A r) (b : B n r) (c : Target n) (t : ℝ) :
    (E (line a b c) p).eval t = ev p a (bshift a b c t) := by
  rw [eval_curve]; unfold ev; apply congrArg (fun z=>MvPolynomial.eval z p)
  funext i; cases i <;> simp [line,bshift]
private theorem line_diff (p : RP n r) (a : A r) (b : B n r) (c : Target n) (t : ℝ) :
  (E (line a b c) p).derivative.eval t =
    ∑ ji,(c ji.1*a ji.2)*ev (MvPolynomial.pderiv (.inr ji) p) a (bshift a b c t) := by
  rw [curve_derivative,Fintype.sum_sum_type]
  simp [line,Polynomial.derivative_mul,Polynomial.eval_finset_sum,Polynomial.eval_mul,
    ←eval_line]
private theorem shift_error (y : Target n) (a : A r) (b : B n r) (c : Target n) (t : ℝ) (j : Fin n) :
    err y a (bshift a b c t) j = err y a b j+t*c j*sqsize a := by
  simp only [err,bshift,sqsize,mul_add,Finset.sum_add_distrib,Finset.mul_sum]
  have hh : (∑ i,a i*(t*(c j*a i)))=(∑ i,t*c j*(a i*a i)) := by
    apply Finset.sum_congr rfl; intro i _; ring
  rw [hh]; ring

/-- All points on a fibre ray through an exactly zero-residual state have the same evaluation. -/
theorem constant_from_zero_residual (y : Target n) (p : RP n r) (hv : v y p=0)
    (a : A r) (base : B n r) (c : Target n) (ha : sqsize a≠0)
    (hbase : ∀ j,err y a base j=0) (s : ℝ) :
    ev p a (bshift a base c s)=ev p a base := by
  let f:=E (line a base c) p
  have hd : f.derivative=0 := by
    apply Polynomial.eq_zero_of_infinite_isRoot
    apply (Set.Ioi_infinite (0:ℝ)).mono; intro t ht
    change f.derivative.eval t=0
    have hv' := ev_v y p a (bshift a base c t)
    rw [hv] at hv'
    have HH : (t*sqsize a)*f.derivative.eval t = 0 := by
      rw [show f.derivative.eval t=_ from line_diff p a base c t]
      rw [Finset.mul_sum]
      calc
        _= ∑ ji,gb y a (bshift a base c t) ji*ev (MvPolynomial.pderiv (.inr ji) p) a (bshift a base c t) := by
          apply Finset.sum_congr rfl; intro ji _
          simp only [gb,shift_error,hbase,zero_add]; ring
        _=0 := by simpa only [ev,map_zero] using hv'.symm
    exact (mul_eq_zero.mp HH).resolve_left (mul_ne_zero (ne_of_gt ht) ha)
  have h := congrArg (Polynomial.eval s) (Polynomial.eq_C_of_derivative_eq_zero hd)
  have h0 := congrArg (Polynomial.eval (0:ℝ)) (Polynomial.eq_C_of_derivative_eq_zero hd)
  have h1 : f.eval s = f.eval 0 := by simpa only [Polynomial.eval_C] using h.trans (by simpa only [Polynomial.eval_C] using h0.symm)
  have bz : bshift a base c 0=base := by funext i; simp [bshift]
  simpa only [f,eval_line,bz] using h1

/-- A true fixed-target positive-regularization rectangular integral is invariant under all
independent lower row shears; no quotient/eigenvector assumptions on the input data. -/
theorem arbitrary_lower_shears {β : ℝ} (hβ : 0<β) (hr : 0<r) (hn : 0<n)
    (y : Target n) (p : RP n r) (hp : Integral β y p) (a : A r) (b : B n r) (s : Target n) :
    ev p a (bshift a b s 1) = ev p a b := by
  by_cases ha : sqsize a=0
  · have aa (i : Fin r) : a i=0 := by
      have hi : a i*a i≤sqsize a := Finset.single_le_sum (f:=fun j=>a j*a j) (fun j _ => mul_self_nonneg _) (Finset.mem_univ i)
      rw [ha] at hi; nlinarith [sq_nonneg (a i)]
    have h : bshift a b s 1=b := by funext i; simp [bshift,aa]
    rw [h]
  let c : Target n := fun j => err y a b j/sqsize a
  let base := bshift a b c (-1)
  have hz (j : Fin n) : err y a base j=0 := by
    dsimp only [base]; rw [shift_error]; dsimp [c]; field_simp [ha]; ring
  have hb : bshift a base c 1=b := by funext i; simp [base,bshift]
  have hs : bshift a base (fun j=>c j+s j) 1=bshift a b s 1 := by funext i; dsimp [base,bshift]; ring
  have hv := ((rectangular_integral_iff_decoupled hβ hr hn y p).mp hp).2
  have l := constant_from_zero_residual y p hv a base (fun j=>c j+s j) ha hz 1
  have r' := constant_from_zero_residual y p hv a base c ha hz 1
  rw [hs] at l; rw [hb] at r'
  exact l.trans r'.symm
end SpecGFAudit.RectangularOriginal
