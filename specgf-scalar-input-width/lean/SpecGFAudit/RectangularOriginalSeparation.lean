import SpecGFAudit.RelativeBlockCusp
import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.Data.Real.Sqrt
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
noncomputable section
open scoped BigOperators
namespace SpecGFAudit.RectangularOriginal
open SpecGFAudit.RelativeBlockCusp
variable {n r : ℕ}
abbrev RP (n r : ℕ) := BP (Fin r) (Fin n×Fin r)
abbrev A (r : ℕ) := Fin r→ℝ
abbrev B (n r : ℕ) := (Fin n×Fin r)→ℝ
abbrev Target (n : ℕ) := Fin n→ℝ
def err (y : Target n) (a : A r) (b : B n r) (j : Fin n) := (∑ i,a i*b (j,i))-y j
def ga (y : Target n) (a : A r) (b : B n r) : A r := fun i => ∑ j,err y a b j*b (j,i)
def gb (y : Target n) (a : A r) (b : B n r) : B n r := fun ji => err y a b ji.1*a ji.2
def sqsize {σ : Type*} [Fintype σ] (x : σ→ℝ) := ∑ i,x i*x i
def xpA (n r : ℕ) (i : Fin r) : RP n r := MvPolynomial.X (.inl i)
def xpB (n r : ℕ) (ji : Fin n×Fin r) : RP n r := MvPolynomial.X (.inr ji)
def errPoly (y : Target n) (j : Fin n) : RP n r :=
  (∑ i,xpA n r i * xpB n r (j,i))-MvPolynomial.C (y j)
def u (y : Target n) (p : RP n r) : RP n r :=
  ∑ i,(∑ j,errPoly y j*xpB n r (j,i))*MvPolynomial.pderiv (.inl i) p
def v (y : Target n) (p : RP n r) : RP n r :=
  ∑ ji, (errPoly y ji.1*xpA n r ji.2)*MvPolynomial.pderiv (.inr ji) p

theorem ev_u (y : Target n) (p : RP n r) (a : A r) (b : B n r) :
    ev (u y p) a b = ∑ i,ga y a b i*ev (MvPolynomial.pderiv (.inl i) p) a b := by
  simp [u,ev,ga,err,errPoly,xpA,xpB]
theorem ev_v (y : Target n) (p : RP n r) (a : A r) (b : B n r) :
    ev (v y p) a b = ∑ ji,gb y a b ji*ev (MvPolynomial.pderiv (.inr ji) p) a b := by
  simp [v,ev,gb,err,errPoly,xpA,xpB]

/-- Actually evaluate all coordinates of the two shaped *true* rectangular loss gradients,
one 1×r row and one rank-at-most-one r×n outer product. -/
def tangent (β : ℝ) (y : Target n) (p : RP n r) (a : A r) (b : B n r) :=
  (∑ i, ga y a b i / Real.sqrt (β+sqsize (ga y a b)) * ev (MvPolynomial.pderiv (.inl i) p) a b)+
  (∑ ji, gb y a b ji / Real.sqrt (β+sqsize (gb y a b)) * ev (MvPolynomial.pderiv (.inr ji) p) a b)
def Reg (y : Target n) (a : A r) (b : B n r) := 0<sqsize (ga y a b) ∧ 0<sqsize (gb y a b)
def Integral (β : ℝ) (y : Target n) (p : RP n r) := ∀ a b, Reg y a b → tangent β y p a b=0
theorem tangent_eq (β : ℝ) (y : Target n) (p : RP n r) (a : A r) (b : B n r) :
    tangent β y p a b=ev (u y p) a b/Real.sqrt (β+sqsize (ga y a b))+
      ev (v y p) a b/Real.sqrt (β+sqsize (gb y a b)) := by
  rw [ev_u,ev_v]; simp only [tangent,div_eq_mul_inv,Finset.sum_mul]
  congr 1 <;> apply Finset.sum_congr rfl <;> intro i _ <;> ring
private theorem es (y : Target n) (a : A r) (b : B n r) (t : ℝ) (ht : t≠0) (j : Fin n) :
    err y (scale t a) (scale t⁻¹ b) j=err y a b j := by
  simp only [err,scale]; congr 1; apply Finset.sum_congr rfl; intro i _; field_simp [ht]
private theorem gas (y : Target n) (a : A r) (b : B n r) (t : ℝ) (ht : t≠0) :
    ga y (scale t a) (scale t⁻¹ b)=scale t⁻¹ (ga y a b) := by
  funext i; simp only [ga,es y a b t ht,scale,Finset.mul_sum]; apply Finset.sum_congr rfl; intro j _; ring
private theorem gbs (y : Target n) (a : A r) (b : B n r) (t : ℝ) (ht : t≠0) :
    gb y (scale t a) (scale t⁻¹ b)=scale t (gb y a b) := by
  funext i; simp only [gb,es y a b t ht,scale]; ring
private theorem ss {σ : Type*} [Fintype σ] (t : ℝ) (x : σ→ℝ) : sqsize (scale t x)=t^2*sqsize x := by
  simp only [sqsize,scale,Finset.mul_sum]; apply Finset.sum_congr rfl; intro i _; ring

/-- Real m=1 and arbitrary output dimension AND latent width: at each regular point the
two genuine gradient contractions separately vanish from a single fixed target hypothesis. -/
theorem actual_rectangular_gradients_separate {β : ℝ} (hβ : 0<β) (y : Target n) (p : RP n r)
    (h : Integral β y p) (a : A r) (b : B n r) (reg : Reg y a b) :
    ev (u y p) a b=0 ∧ ev (v y p) a b=0 := by
  let x:=sqsize (ga y a b)
  let z:=sqsize (gb y a b)
  let A₀ : ℝ→ℝ := fun t => Real.sqrt (β+t^2*z)
  let B₀ : ℝ→ℝ := fun t => Real.sqrt (β*t^2+x)
  have hx : 0<x := reg.1
  have hz : 0<z := reg.2
  apply block_cusp _ _ a b A₀ B₀ (Real.continuous_sqrt.comp (by fun_prop)) (Real.continuous_sqrt.comp (by fun_prop))
    (by simpa [A₀] using (Real.sqrt_pos.mpr hβ).ne') (by simpa [B₀] using (Real.sqrt_pos.mpr hx).ne')
    (by simpa [B₀] using (Real.sqrt_pos.mpr (add_pos hβ hx)).ne')
  intro t ht
  have x' : sqsize (ga y (scale t a) (scale t⁻¹ b))=t⁻¹^2*x := by rw [gas y a b t ht,ss]
  have z' : sqsize (gb y (scale t a) (scale t⁻¹ b))=t^2*z := by rw [gbs y a b t ht,ss]
  have reg' : Reg y (scale t a) (scale t⁻¹ b) :=
    ⟨by rw [x']; exact mul_pos (sq_pos_of_ne_zero (inv_ne_zero ht)) hx,
     by rw [z']; exact mul_pos (sq_pos_of_ne_zero ht) hz⟩
  have h0 := h _ _ reg'
  rw [tangent_eq,x',z'] at h0
  let d := Real.sqrt (β+t⁻¹^2*x)
  have hd : d≠0 := (Real.sqrt_pos.mpr (add_pos_of_pos_of_nonneg hβ (mul_nonneg (sq_nonneg _) hx.le))).ne'
  have ha : A₀ t≠0 := (Real.sqrt_pos.mpr (add_pos_of_pos_of_nonneg hβ (mul_nonneg (sq_nonneg _) hz.le))).ne'
  have h0' : ev (u y p) (scale t a) (scale t⁻¹ b)/d+ev (v y p) (scale t a) (scale t⁻¹ b)/(A₀ t)=0 := h0
  field_simp [hd,ha] at h0'
  have hb : B₀ t=|t| * d := by
    dsimp [B₀,d]; rw [←Real.sqrt_sq_eq_abs t,←Real.sqrt_mul (sq_nonneg t)]
    congr 1; field_simp [ht] <;> ring
  rw [hb]
  calc
    _= |t| * (ev (u y p) (scale t a) (scale t⁻¹ b)*A₀ t+
      ev (v y p) (scale t a) (scale t⁻¹ b)*d) := by ring
    _=0 := by
      have hsum : ev (u y p) (scale t a) (scale t⁻¹ b)*A₀ t+ev (v y p) (scale t a) (scale t⁻¹ b)*d=0 := by simpa only [one_div,mul_zero,mul_comm d] using h0'
      rw [hsum,mul_zero]

private theorem big_box_regular (hr : 0<r) (hn : 0<n) (y : Target n) (a : A r) (b : B n r)
    (ha : ∀ i, (∑ j,|y j|)+1<a i) (hb : ∀ ji,(∑ j,|y j|)+1<b ji) : Reg y a b := by
  let i0 : Fin r := ⟨0,hr⟩
  let j0 : Fin n := ⟨0,hn⟩
  have hsum : 0≤∑ j,|y j| := Finset.sum_nonneg (fun j _ => abs_nonneg (y j))
  have ap (i) : 0<a i := by linarith [ha i]
  have bp (ji) : 1<b ji := by linarith [hb ji]
  have ep (j) : 0<err y a b j := by
    have yz : y j≤∑ k,|y k| := (le_abs_self (y j)).trans (Finset.single_le_sum (f:=fun k=>|y k|)
      (fun k _=>abs_nonneg (y k)) (Finset.mem_univ j))
    have hprod : a i0≤a i0*b (j,i0) := by nlinarith [mul_pos (ap i0) (sub_pos.mpr (bp (j,i0)))]
    have hs : a i0*b (j,i0)≤∑ i,a i*b (j,i) := Finset.single_le_sum (f:=fun i=>a i*b (j,i))
      (fun i _ => mul_nonneg (ap i).le (by linarith [bp (j,i)])) (Finset.mem_univ i0)
    unfold err; linarith [ha i0]
  have gp (i) : 0<ga y a b i :=
    lt_of_lt_of_le (mul_pos (ep j0) (show 0<b (j0,i) by linarith [bp (j0,i)]))
      (Finset.single_le_sum (f:=fun j=>err y a b j*b (j,i))
        (fun j _ => mul_nonneg (ep j).le (by linarith [bp (j,i)])) (Finset.mem_univ j0))
  have hp (ji) : 0<gb y a b ji := mul_pos (ep ji.1) (ap ji.2)
  have ssize {σ : Type} [Fintype σ] (z : σ→ℝ) (i : σ) (h : 0<z i) : 0<sqsize z :=
    lt_of_lt_of_le (mul_pos h h) (Finset.single_le_sum (f:=fun k=>z k*z k)
       (fun k _=>mul_self_nonneg _) (Finset.mem_univ i))
  exact ⟨ssize _ i0 (gp i0),ssize _ (j0,i0) (hp _)⟩

private theorem regular_zero_poly (hr : 0<r) (hn : 0<n) (y : Target n) (f : RP n r)
    (h : ∀ a b,Reg y a b→ev f a b=0) : f=0 := by
  apply MvPolynomial.funext_set (fun _=>Set.Ioi ((∑ j,|y j|)+1)) (fun _=>Set.Ioi_infinite _)
  intro g hg
  let a : A r := fun i=>g (.inl i)
  let b : B n r := fun ji=>g (.inr ji)
  have H : Sum.elim a b=g := by funext i; cases i <;> rfl
  have reg := big_box_regular hr hn y a b (fun i=>hg (.inl i) trivial) (fun i=>hg (.inr i) trivial)
  simpa [ev,H] using h a b reg

/-- Global identities in the polynomial ring, including both zero-gradient boundaries.
This is original rectangular decoupling, not separate arbitrary row/column shear invariance. -/
theorem rectangular_integral_iff_decoupled {β : ℝ} (hβ : 0<β) (hr : 0<r) (hn : 0<n)
    (y : Target n) (p : RP n r) : Integral β y p ↔ u y p=0 ∧ v y p=0 := by
  constructor
  · intro h
    exact ⟨regular_zero_poly hr hn y _ (fun a b hreg=>(actual_rectangular_gradients_separate hβ y p h a b hreg).1),
      regular_zero_poly hr hn y _ (fun a b hreg=>(actual_rectangular_gradients_separate hβ y p h a b hreg).2)⟩
  · rintro ⟨u0,v0⟩ a b _
    rw [tangent_eq,u0,v0]; simp [ev]

end SpecGFAudit.RectangularOriginal
