import SpecGFAudit.RectangularSubcritical
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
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



private theorem unchanged_derivative {σ : Type*} [Fintype σ] [DecidableEq σ]
    (p : MvPolynomial σ ℝ) (z v : σ→ℝ)
    (h : ∀ t : ℝ, MvPolynomial.eval (fun i=> z i+t*v i) p=MvPolynomial.eval z p) :
    ∑ i,v i*MvPolynomial.eval z (MvPolynomial.pderiv i p)=0 := by
  let g:=fun i=> Polynomial.C (z i)+Polynomial.X*Polynomial.C (v i)
  let f:=E g p
  have he (q : MvPolynomial σ ℝ) (t : ℝ) : (E g q).eval t=MvPolynomial.eval (fun i=>z i+t*v i) q := by
    rw [eval_curve]; simp only [g,Polynomial.eval_add,Polynomial.eval_mul,Polynomial.eval_C,Polynomial.eval_X]
  have hc : f=Polynomial.C (MvPolynomial.eval z p) := by
    apply sub_eq_zero.mp; apply Polynomial.eq_zero_of_infinite_isRoot
    apply Set.infinite_univ.mono; intro t _
    change (f-Polynomial.C _).eval t=0
    simp only [f,Polynomial.eval_sub,Polynomial.eval_C,he,h,sub_self]
  have fd : f.derivative.eval 0=0 := by rw [hc,Polynomial.derivative_C,Polynomial.eval_zero]
  change (E g p).derivative.eval 0=0 at fd;rw [curve_derivative] at fd
  simpa only [Polynomial.eval_finset_sum,Polynomial.eval_mul,he,zero_mul,add_zero,
    g,Polynomial.derivative_add,Polynomial.derivative_C,Polynomial.derivative_mul,Polynomial.derivative_X,
    mul_zero,one_mul,zero_add,Polynomial.eval_C] using fd

private def stack (ι : Fin (n+1) ↪ Fin r) (a : A r) (b : B n r) :
   Matrix (Fin (n+1)) (Fin (n+1)) ℝ := fun j k=>Fin.cases (a (ι k)) (fun l=>b (l,ι k)) j
def determinantWitness (ι : Fin (n+1) ↪ Fin r) : RP n r :=
  Matrix.det (fun j k=>Fin.cases (xpA n r (ι k)) (fun l=>xpB n r (l,ι k)) j)
private theorem ev_detW (ι : Fin (n+1) ↪ Fin r) (a : A r) (b : B n r) :
 ev (determinantWitness ι) a b = (stack ι a b).det := by
  unfold ev determinantWitness
  rw [RingHom.map_det]
  congr 1
  ext j k
  induction j using Fin.cases with
  | zero => simp [stack,xpA]
  | succ l => simp [stack,xpB]
private theorem top_unchanged (ι : Fin (n+1) ↪ Fin r) (y : Target n) (a : A r) (b : B n r) (t : ℝ) :
   ev (determinantWitness ι) (fun i=>a i+t*ga y a b i) b=ev (determinantWitness ι) a b := by
  let M:=stack ι a b
  let c : Fin (n+1)→ℝ:=Fin.cases 1 (fun l=>t*err y a b l)
  have mat : stack ι (fun i=>a i+t*ga y a b i) b = M.updateRow 0 (∑ j,c j • M j) := by
    ext j k
    induction j using Fin.cases with
    | zero =>
      rw [Matrix.updateRow_self,Finset.sum_apply,Fin.sum_univ_succ]
      simp [M,stack,c,ga,Finset.mul_sum,mul_assoc]
    | succ l => rw [Matrix.updateRow_ne (Fin.succ_ne_zero _)]; rfl
  rw [ev_detW,mat,Matrix.det_updateRow_sum,ev_detW]
  simp [M,c]
private theorem lower_unchanged (ι : Fin (n+1) ↪ Fin r) (y : Target n) (a : A r) (b : B n r) (t : ℝ) :
   ev (determinantWitness ι) a (fun ji=>b ji+t*gb y a b ji)=ev (determinantWitness ι) a b := by
  rw [ev_detW,ev_detW]
  apply Matrix.det_eq_of_forall_row_eq_smul_add_const (Fin.cases 0 (fun l=>t*err y a b l)) 0 (by simp)
  intro i k
  induction i using Fin.cases with
  | zero => simp [stack]
  | succ l => simp [stack,gb,mul_assoc]

theorem determinant_witness_integral {β : ℝ} (hβ : 0<β) (hr : 0<r) (hn : 0<n)
    (y : Target n) (ι : Fin (n+1) ↪ Fin r) : Integral β y (determinantWitness ι) := by
  intro a b _
  let p:=determinantWitness ι
  let coords:=Sum.elim a b
  have h1 : ev (u y p) a b=0 := by
    have h:=unchanged_derivative p coords (Sum.elim (ga y a b) (fun _=>0)) (by
      intro t
      have he : (fun i=>coords i+t*Sum.elim (ga y a b) (fun _=>0) i)=
          Sum.elim (fun i=>a i+t*ga y a b i) b := by funext i; cases i <;> simp [coords]
      rw [he]; exact top_unchanged ι y a b t)
    rw [ev_u]; simpa [Fintype.sum_sum_type,coords,ev] using h
  have h2 : ev (v y p) a b=0 := by
    have h:=unchanged_derivative p coords (Sum.elim (fun _=>0) (gb y a b)) (by
      intro t
      have he : (fun i=>coords i+t*Sum.elim (fun _=>0) (gb y a b) i)=
          Sum.elim a (fun i=>b i+t*gb y a b i) := by funext i; cases i <;> simp [coords]
      rw [he]; exact lower_unchanged ι y a b t)
    rw [ev_v]; simpa [Fintype.sum_sum_type,coords,ev] using h
  change tangent β y p a b=0; rw [tangent_eq,h1,h2]; simp

theorem determinant_witness_nonconstant (ι : Fin (n+1) ↪ Fin r) :
  ¬∃ c : ℝ,determinantWitness ι=MvPolynomial.C c := by
  classical
  let a : A r := fun i=>if i=ι 0 then 1 else 0
  let b : B n r := fun ji=>if ji.2=ι ji.1.succ then 1 else 0
  have ident : stack ι a b=1 := by
    ext j k; induction j using Fin.cases with
    | zero => simp [stack,a,Matrix.one_apply,ι.injective.eq_iff,eq_comm]
    | succ l => simp [stack,b,Matrix.one_apply,ι.injective.eq_iff,eq_comm]
  have null : stack ι 0 0=0 := by ext j k; induction j using Fin.cases <;> rfl
  rintro ⟨c,hc⟩
  have h1:=ev_detW ι a b
  have h0:=ev_detW ι 0 0
  rw [hc,ident,Matrix.det_one] at h1
  rw [hc,null,Matrix.det_zero (show Nonempty (Fin (n+1)) from ⟨0⟩)] at h0
  simp only [ev,MvPolynomial.eval_C] at h0 h1
  linarith

/-- Sharp threshold for existence, as distinct from a description of every generator
above threshold: actual rectangular β-regularized flow and any fixed target y. -/
theorem actual_nonconstant_exists_iff {β : ℝ} (hβ : 0<β) (hr : 0<r) (hn : 0<n) (y : Target n) :
    (∃ p : RP n r, Integral β y p ∧ ¬∃ c : ℝ,p=MvPolynomial.C c) ↔ n<r := by
  constructor
  · rintro ⟨p,hp,hc⟩; by_contra! h
    exact hc ((actual_subcritical_iff_constant hβ hr h y p).mp hp)
  · intro h
    let ι : Fin (n+1) ↪ Fin r := ⟨Fin.castLE h,fun _ _ z=>Fin.ext (congrArg (fun t:Fin r=>t.val) z)⟩
    exact ⟨_,determinant_witness_integral hβ hr hn y ι,determinant_witness_nonconstant ι⟩
theorem shaped_nonconstant_exists_iff (F : SpecGFAudit.CompactScalarShears.PerspectiveShape)
    {tau : ℝ} (ht : 0<tau) (hr : 0<r) (hn : 0<n) (y : Target n) :
    (∃ p : RP n r, ShapeIntegral F tau y p ∧ ¬∃ c : ℝ,p=MvPolynomial.C c) ↔ n<r := by
  have hβ : (0:ℝ)<1 := by norm_num
  simp only [rectangular_shape_iff_reg F ht hβ hr hn y]; exact actual_nonconstant_exists_iff hβ hr hn y
end SpecGFAudit.RectangularOriginal
