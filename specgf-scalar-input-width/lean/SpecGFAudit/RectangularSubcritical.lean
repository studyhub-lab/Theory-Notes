import SpecGFAudit.GramPencilKernel
import SpecGFAudit.RectangularPerspective
noncomputable section
open scoped BigOperators
namespace SpecGFAudit.RectangularOriginal
open SpecGFAudit.RelativeBlockCusp
open SpecGFAudit.GramPencil
variable {n r : ℕ}
private abbrev CC (z : ℝ) : T r := Polynomial.C (MvPolynomial.C z)
private def dir (ι : Fin r ↪ Fin n) (ji : Fin n×Fin r) : ℝ := if ji.1=ι ji.2 then 1 else 0
private def bx (b : B n r) (ι : Fin r ↪ Fin n) (ji : Fin n×Fin r) : T r :=
  CC (b ji)+Polynomial.X*CC (dir ι ji)
private def sp (b : B n r) (ι : Fin r ↪ Fin n) : RP n r →+* T r :=
  MvPolynomial.eval₂Hom (Polynomial.C.comp MvPolynomial.C)
     (Sum.elim (fun i=>Polynomial.C (MvPolynomial.X i)) (bx b ι))
private theorem sp_A (b : B n r) (ι : Fin r ↪ Fin n) (i : Fin r) :
    sp b ι (xpA n r i)=Polynomial.C (MvPolynomial.X i) := by simp [xpA,sp]
private theorem sp_B (b : B n r) (ι : Fin r ↪ Fin n) (j : Fin n×Fin r) :
    sp b ι (xpB n r j)=bx b ι j := by simp [xpB,sp]

private theorem derivative_eq (b : B n r) (ι : Fin r ↪ Fin n) (p : RP n r) (i : Fin r) :
  dp i (sp b ι p)=sp b ι (MvPolynomial.pderiv (.inl i) p) := by
  classical
  induction p using MvPolynomial.induction_on with
  | C c => simp [sp,MvPolynomial.pderiv_C]
  | add p q hp hq => simp only [map_add,dp_add,hp,hq]
  | mul_X p l ih =>
    rw [map_mul,dp_mul,ih,MvPolynomial.pderiv_mul,map_add,map_mul,map_mul]
    cases l with
    | inl j =>
      by_cases h : j=i <;> simp [sp,dp_C,MvPolynomial.pderiv_X,Pi.single_apply,h]
    | inr ji =>
      simp [sp,bx,dp_add,dp_mul,MvPolynomial.pderiv_X,Pi.single_apply,MvPolynomial.pderiv_C]

private def E0 (y : Target n) (b : B n r) (j : Fin n) : S r :=
    (∑ i,MvPolynomial.X i * MvPolynomial.C (b (j,i))) - MvPolynomial.C (y j)
private def E1 (ι : Fin r ↪ Fin n) (j : Fin n) : S r :=
    ∑ i,MvPolynomial.X i* MvPolynomial.C (dir ι (j,i))
private theorem err_sp (y : Target n) (b : B n r) (ι : Fin r ↪ Fin n) (j : Fin n) :
 sp b ι (errPoly y j)=Polynomial.C (E0 y b j)+Polynomial.X*Polynomial.C (E1 ι j) := by
  simp only [errPoly,map_sub,map_sum,map_mul,sp_A,sp_B,bx,E0,E1,mul_add,Finset.sum_add_distrib,Finset.mul_sum]
  have h : ∀ i : Fin r,(Polynomial.C (MvPolynomial.X i) : T r)*(Polynomial.X*CC (dir ι (j,i)))=
      Polynomial.X*(Polynomial.C (MvPolynomial.X i)*CC (dir ι (j,i))) := by intro i; ring
  simp only [h,sp,MvPolynomial.eval₂Hom_C,RingHom.comp_apply,CC]; ring
private def W0 (y : Target n) (b : B n r) (i : Fin r) : S r :=
   ∑ j,E0 y b j*MvPolynomial.C (b (j,i))
private def W1 (y : Target n) (b : B n r) (ι : Fin r ↪ Fin n) (i : Fin r) : S r :=
   ∑ j,(E0 y b j*MvPolynomial.C (dir ι (j,i))+E1 ι j*MvPolynomial.C (b (j,i)))
private theorem char2 (ι : Fin r ↪ Fin n) (i : Fin r) :
    (∑ j,E1 ι j*MvPolynomial.C (dir ι (j,i))) = MvPolynomial.X i := by
  classical
  simp [dir,E1,apply_ite,mul_ite,ι.injective.eq_iff]
private theorem ga_sp (y : Target n) (b : B n r) (ι : Fin r ↪ Fin n) (i : Fin r) :
 sp b ι (∑ j,errPoly y j*xpB n r (j,i))=
  Polynomial.X^2 * Polynomial.C (MvPolynomial.X i)+Polynomial.X*Polynomial.C (W1 y b ι i)+Polynomial.C (W0 y b i) := by
  have hh (j : Fin n) :
    (Polynomial.C (E0 y b j)+Polynomial.X*Polynomial.C (E1 ι j))*bx b ι (j,i)=
         Polynomial.X^2*Polynomial.C (E1 ι j*MvPolynomial.C (dir ι (j,i)))+
         Polynomial.X*Polynomial.C (E0 y b j*MvPolynomial.C (dir ι (j,i))+E1 ι j*MvPolynomial.C (b (j,i)))+
         Polynomial.C (E0 y b j*MvPolynomial.C (b (j,i))) := by simp only [bx,CC,map_add,map_mul]; ring
  rw [←char2 ι i]
  simp only [map_sum,map_mul,err_sp,sp_B,hh,Finset.sum_add_distrib,Finset.mul_sum,W0,W1,map_add,mul_add]

/-- Evaluating the true polynomial upper-gradient contraction on the physically admissible
B(t)=B+tJ gives literally the polynomial pencil, with two independent lower coefficients. -/
theorem true_upper_pencil (y : Target n) (b : B n r) (ι : Fin r ↪ Fin n) (p : RP n r) :
 sp b ι (u y p)=pencil (W0 y b) (W1 y b ι) (sp b ι p) := by
  unfold u pencil; rw [map_sum]; apply Finset.sum_congr rfl; intro i _
  rw [map_mul,ga_sp,←derivative_eq]; ring

private theorem coeff0_eval (p : RP n r) (b : B n r) (ι : Fin r ↪ Fin n) (a : A r) :
  MvPolynomial.eval a ((sp b ι p).coeff 0) = ev p a b := by
  induction p using MvPolynomial.induction_on with
  | C c => simp [sp,ev]
  | add p q hp hq => simp only [map_add,Polynomial.coeff_add,ev] at *; rw [hp,hq]
  | mul_X p l ih =>
    cases l with
    | inl i => simpa [sp,bx,ev,Polynomial.coeff_mul,Finset.antidiagonal_zero] using
                  congrArg (fun x=>x*a i) ih
    | inr ji => simpa [sp,bx,ev,Polynomial.coeff_mul,Finset.antidiagonal_zero,CC] using
                  congrArg (fun x=>x*b ji) ih

theorem independent_of_upper_subcritical (y : Target n) (p : RP n r) (hrn : r≤n) (h : u y p=0)
    (b : B n r) (a a' : A r) : ev p a b=ev p a' b := by
  let ι : Fin r ↪ Fin n := ⟨Fin.castLE hrn, fun _ _ z=>Fin.ext (congrArg (fun t : Fin n=>t.val) z)⟩
  have hz : pencil (W0 y b) (W1 y b ι) (sp b ι p)=0 := by rw [←true_upper_pencil,h,map_zero]
  have H:=pencil_kernel _ _ _ hz 0
  rw [←coeff0_eval p b ι a,←coeff0_eval p b ι a',H,MvPolynomial.eval_C,MvPolynomial.eval_C]
/-- A block-independent map invariant under each true finite lower shear is constant.
Each of finitely many leaves is inserted as a rank-one update, with arbitrary subcritical width. -/
private theorem eliminate_leaves (p : RP n r)
   (upper : ∀ (b:B n r) (a a':A r),ev p a b=ev p a' b)
   (lower : ∀ (a:A r) (b:B n r) (s:Target n),ev p a (bshift a b s 1)=ev p a b)
   (a : A r) (b : B n r) : ev p a b=ev p 0 0 := by
  classical
  let part (J : Finset (Fin n)) : B n r := fun ji=> if ji.1∈J then b ji else 0
  have step (J : Finset (Fin n)) : ev p 0 (part J)=ev p 0 0 := by
    induction J using Finset.induction_on with
    | empty =>
      have z : part ∅=0 := by funext ji; simp [part]
      rw [z]
    | @insert j J hj ih =>
      let w : A r:=fun i=>b (j,i)
      let s : Target n:=fun l=>if l=j then 1 else 0
      have shift : bshift w (part J) s 1=part (insert j J) := by
        funext ji; rcases ji with ⟨l,i⟩; by_cases e:l=j
        · subst l; simp [bshift,part,s,w,hj]
        · simp [bshift,part,s,w,e]
      calc
        _= ev p w (part (insert j J)) := upper _ _ _
        _= ev p w (part J) := by simpa only [shift] using lower w (part J) s
        _= ev p 0 (part J) := upper _ _ _
        _= _ := ih
  have e: part Finset.univ=b := by funext ji; simp [part]
  exact (upper b a 0).trans (by simpa only [e] using step Finset.univ)

/-- All fixed targets, any n≥r≥1: original rectangular regularized SpecGF has no
nonconstant polynomial first integrals. This is the entire subcritical 1×n family. -/
theorem actual_subcritical_iff_constant {β : ℝ} (hβ : 0<β) (hr : 0<r) (hrn : r≤n)
    (y : Target n) (p : RP n r) : Integral β y p ↔ ∃ c : ℝ, p=MvPolynomial.C c := by
  have hn : 0<n:=lt_of_lt_of_le hr hrn
  constructor
  · intro h
    have hu := ((rectangular_integral_iff_decoupled hβ hr hn y p).mp h).1
    have e:=eliminate_leaves p (independent_of_upper_subcritical y p hrn hu)
      (arbitrary_lower_shears hβ hr hn y p h)
    refine ⟨ev p 0 0,?_⟩
    apply MvPolynomial.funext; intro g
    have hg : Sum.elim (fun i=>g (.inl i)) (fun i=>g (.inr i))=g := by funext i; cases i <;> rfl
    simpa only [ev,hg,MvPolynomial.eval_C] using e (fun i=>g (.inl i)) (fun i=>g (.inr i))
  · rintro ⟨c,rfl⟩
    apply (rectangular_integral_iff_decoupled hβ hr hn y _).mpr; simp [u,v]

theorem shaped_subcritical_iff_constant (F : SpecGFAudit.CompactScalarShears.PerspectiveShape)
    {tau : ℝ} (ht : 0<tau) (hr : 0<r) (hrn : r≤n) (y : Target n) (p : RP n r) :
    ShapeIntegral F tau y p ↔ ∃ c : ℝ,p=MvPolynomial.C c :=
  (rectangular_shape_iff_reg F ht (show (0:ℝ)<1 by norm_num) hr (lt_of_lt_of_le hr hrn) y p).trans
    (actual_subcritical_iff_constant (by norm_num) hr hrn y p)

end SpecGFAudit.RectangularOriginal
