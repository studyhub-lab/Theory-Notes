import SpecGFAudit.CompactScalarShears
import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.Data.Fintype.BigOperators

noncomputable section
open scoped BigOperators
namespace SpecGFAudit.CompactScalarShears
variable {r : ℕ}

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

def slide (a b : V r) (t : ℝ) : V r := fun i => a i+t*b i
private def topcurve (a b : V r) : (Fin r ⊕ Fin r) → Polynomial ℝ :=
  Sum.elim (fun i => Polynomial.C (a i)+Polynomial.X*Polynomial.C (b i)) (fun i => Polynomial.C (b i))
private def botcurve (a b : V r) : (Fin r ⊕ Fin r) → Polynomial ℝ :=
  Sum.elim (fun i => Polynomial.C (a i)) (fun i => Polynomial.C (b i)+Polynomial.X*Polynomial.C (a i))

private theorem eval_top (p : P r) (a b : V r) (t : ℝ) :
    (E (topcurve a b) p).eval t = ev p (slide a b t) b := by
  rw [eval_curve]; unfold ev; apply congrArg (fun z => MvPolynomial.eval z p)
  funext i; cases i <;> simp [topcurve,slide] <;> ring
private theorem eval_bot (p : P r) (a b : V r) (t : ℝ) :
    (E (botcurve a b) p).eval t = ev p a (slide b a t) := by
  rw [eval_curve]; unfold ev; apply congrArg (fun z => MvPolynomial.eval z p)
  funext i; cases i <;> simp [botcurve,slide] <;> ring
private theorem diff_top (p : P r) (a b : V r) :
    (E (topcurve a b) p).derivative = E (topcurve a b) (upper p) := by
  rw [curve_derivative,Fintype.sum_sum_type]
  simp [upper, dA, topcurve,E,Polynomial.derivative_mul]
private theorem diff_bot (p : P r) (a b : V r) :
    (E (botcurve a b) p).derivative = E (botcurve a b) (lower p) := by
  rw [curve_derivative,Fintype.sum_sum_type]
  simp [lower, dB, botcurve,E,Polynomial.derivative_mul]

private theorem eval_constant {f : Polynomial ℝ} (h : f.derivative=0) (t : ℝ) : f.eval t=f.eval 0 := by
  rw [Polynomial.eq_C_of_derivative_eq_zero h]; simp
@[simp] theorem slide_zero (a b : V r) : slide a b 0=a := by funext i; simp [slide]

/-- Integrated shears with no full-rank or nonzero restriction on starting states. -/
theorem integral_finite_shears (hr : 0<r) {p : P r} {y : ℝ} (h : IsIntegral y p)
    (a b : V r) (t : ℝ) :
    ev p (slide a b t) b=ev p a b ∧ ev p a (slide b a t)=ev p a b := by
  obtain ⟨hu,hl⟩ := (compact_integral_iff_shear_generators hr y p).mp h
  have u := eval_constant (show (E (topcurve a b) p).derivative=0 by rw [diff_top,hu,map_zero]) t
  have l := eval_constant (show (E (botcurve a b) p).derivative=0 by rw [diff_bot,hl,map_zero]) t
  simpa only [eval_top,eval_bot,slide_zero] using And.intro u l

/-- Conversely, invariance under all additive shears implies the genuine coupled polar condition. -/
theorem finite_shears_iff_integral (hr : 0<r) (p : P r) (y : ℝ) :
    (∀ a b : V r, ∀ t : ℝ, ev p (slide a b t) b=ev p a b ∧ ev p a (slide b a t)=ev p a b)
    ↔ IsIntegral y p := by
  refine ⟨?_,fun h => integral_finite_shears hr h⟩
  intro h a b reg
  have hc (f : Polynomial ℝ) (k : ℝ) (hk : ∀ t, f.eval t=k) : f=Polynomial.C k := by
    apply sub_eq_zero.mp; apply Polynomial.eq_zero_of_infinite_isRoot
    refine Set.infinite_univ.mono (fun x _ => ?_); change (f-Polynomial.C k).eval x=0
    simp [hk]
  have u := hc (E (topcurve a b) p) (ev p a b) (fun t => (eval_top _ _ _ _).trans (h a b t).1)
  have l := hc (E (botcurve a b) p) (ev p a b) (fun t => (eval_bot _ _ _ _).trans (h a b t).2)
  have h0 := congrArg Polynomial.derivative u
  have h1 := congrArg Polynomial.derivative l
  rw [diff_top,Polynomial.derivative_C] at h0
  rw [diff_bot,Polynomial.derivative_C] at h1
  have hu := congrArg (Polynomial.eval (0:ℝ)) h0
  have hl := congrArg (Polynomial.eval (0:ℝ)) h1
  simp only [eval_top,eval_bot,slide_zero,Polynomial.eval_zero] at hu hl
  rw [tangent_eq,hu,hl]; ring
end SpecGFAudit.CompactScalarShears
