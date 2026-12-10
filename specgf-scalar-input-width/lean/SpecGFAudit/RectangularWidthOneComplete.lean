import SpecGFAudit.RectangularLowerShears
noncomputable section
open scoped BigOperators
namespace SpecGFAudit.RectangularOriginal
open SpecGFAudit.RelativeBlockCusp
variable {n : ℕ}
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



private def axis (j0 : Fin n) : B n 1 := fun ji => if ji.1=j0 then 1 else 0
private def acurve (j0 : Fin n) : (Fin 1 ⊕ Fin n×Fin 1)→Polynomial ℝ :=
  Sum.elim (fun _=>Polynomial.X) (fun ji=>Polynomial.C (axis j0 ji))
private theorem base_eval (j0 : Fin n) (p : RP n 1) (t : ℝ) :
  (E (acurve j0) p).eval t=ev p (fun _=>t) (axis j0) := by
  rw [eval_curve]; unfold ev; apply congrArg (fun z=>MvPolynomial.eval z p)
  funext i; cases i <;> simp [acurve]
private theorem axis_gradient (y : Target n) (j0 : Fin n) (t : ℝ) (i : Fin 1) :
  ga y (fun _=>t) (axis j0) i=t-y j0 := by
  classical
  simp [ga,err,axis,mul_ite]
private theorem ev_zero_aux (a : A 1) (b : B n 1) : ev (0 : RP n 1) a b=0 := by simp [ev]
private theorem scalar_on_axis (y : Target n) (p : RP n 1) (hu : u y p=0) (j0 : Fin n) :
    ∃ c : ℝ, ∀ t : ℝ, ev p (fun _=>t) (axis j0) = c := by
  let f:=E (acurve j0) p
  have hd (t : ℝ) : f.derivative.eval t=ev (MvPolynomial.pderiv (.inl (0 : Fin 1)) p) (fun _=>t) (axis j0) := by
    dsimp only [f]; rw [curve_derivative,Fintype.sum_sum_type]
    simp [acurve,Fintype.sum_unique,←base_eval]
  have hz : f.derivative=0 := by
    apply Polynomial.eq_zero_of_infinite_isRoot
    apply (Set.Ioi_infinite (y j0)).mono
    intro t ht; change f.derivative.eval t=0
    have h:=ev_u y p (fun _=>t) (axis j0)
    simp only [hu,ev_zero_aux,axis_gradient,Fintype.sum_unique] at h
    rw [hd]; exact (mul_eq_zero.mp h.symm).resolve_left (sub_ne_zero.mpr (ne_of_gt ht))
  refine ⟨f.coeff 0,fun t=>?_⟩
  have hh:=congrArg (Polynomial.eval t) (Polynomial.eq_C_of_derivative_eq_zero hz)
  simpa only [f,base_eval,Polynomial.eval_C] using hh

/-- Full fixed-target scalar-hidden-layer theorem with genuine rectangular output: every
polynomial first integral is a constant; input/output are not both assumed scalar. -/
theorem hidden_width_one_integral_iff_constant {β : ℝ} (hβ : 0<β) (hn : 0<n)
    (y : Target n) (p : RP n 1) :
    Integral β y p ↔ ∃ c : ℝ,p=MvPolynomial.C c := by
  constructor
  · intro hp
    let j0 : Fin n := ⟨0,hn⟩
    have hu:=((rectangular_integral_iff_decoupled hβ (by decide) hn y p).mp hp).1
    obtain ⟨c,hc⟩:=scalar_on_axis y p hu j0
    refine ⟨c,?_⟩
    apply MvPolynomial.funext_set (fun _=>Set.Ioi (0:ℝ)) (fun _=>Set.Ioi_infinite _)
    intro g hg
    let t:=g (.inl 0)
    let a : A 1:=fun _=>t
    let b : B n 1:=fun ji=>g (.inr ji)
    have htg : t≠0:=ne_of_gt (hg (.inl 0) trivial)
    let s : Target n:=fun j=>(axis j0 (j,0)-b (j,0))/t
    have hg' : Sum.elim a b=g := by
      funext i; cases i with
      | inl i => have h : i=0 := Subsingleton.elim _ _; subst i; rfl
      | inr i => rfl
    have haxis : bshift a b s 1=axis j0 := by
      funext ji; rcases ji with ⟨j,i⟩
      have hi : i=0:=Subsingleton.elim _ _; subst i
      dsimp only [bshift,s,a]; field_simp [htg]; ring
    have H:=arbitrary_lower_shears hβ (by decide) hn y p hp a b s
    rw [haxis] at H
    rw [MvPolynomial.eval_C]
    simpa only [ev,hg'] using H.symm.trans (hc t)
  · rintro ⟨c,rfl⟩
    apply (rectangular_integral_iff_decoupled hβ (by decide) hn y _).mpr
    simp [u,v]
end SpecGFAudit.RectangularOriginal
