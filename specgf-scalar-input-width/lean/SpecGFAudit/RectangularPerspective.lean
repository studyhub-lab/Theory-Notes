import SpecGFAudit.ClippedScalarUniversality
import SpecGFAudit.RectangularWidthOneComplete
noncomputable section
open scoped BigOperators
namespace SpecGFAudit.RectangularOriginal
open SpecGFAudit.RelativeBlockCusp
open SpecGFAudit.CompactScalarShears (PerspectiveShape hardClip)
variable {r n:ℕ}
def shapedLie (F : PerspectiveShape) (tau : ℝ) (y : Target n) (p : RP n r) (a : A r) (b : B n r) :=
  (∑ i, ga y a b i / F.val tau (Real.sqrt (sqsize (ga y a b))) * ev (MvPolynomial.pderiv (.inl i) p) a b)+
  (∑ ji, gb y a b ji / F.val tau (Real.sqrt (sqsize (gb y a b))) * ev (MvPolynomial.pderiv (.inr ji) p) a b)
def ShapeIntegral (F : PerspectiveShape) (tau : ℝ) (y : Target n) (p : RP n r) :=
  ∀ a b,Reg y a b → shapedLie F tau y p a b=0
private theorem fact (F : PerspectiveShape) (tau : ℝ) (y : Target n) (p : RP n r) (a : A r) (b : B n r) :
    shapedLie F tau y p a b=
      ev (u y p) a b/F.val tau (Real.sqrt (sqsize (ga y a b)))+
      ev (v y p) a b/F.val tau (Real.sqrt (sqsize (gb y a b))) := by
  rw [ev_u,ev_v]; simp only [shapedLie,div_eq_mul_inv,Finset.sum_mul]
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


private theorem shape_separate (F : PerspectiveShape) {tau : ℝ} (htau : 0<tau)
   (y : Target n) (p : RP n r) (hp : ShapeIntegral F tau y p) (a : A r) (b : B n r) (reg : Reg y a b) :
  ev (u y p) a b=0 ∧ ev (v y p) a b=0 := by
  let x:= Real.sqrt (sqsize (ga y a b)); let z:= Real.sqrt (sqsize (gb y a b))
  have hx : 0<x:=Real.sqrt_pos.mpr reg.1
  have hz : 0<z:=Real.sqrt_pos.mpr reg.2
  let A₀ : ℝ→ℝ := fun t=>F.val tau (|t| *z)
  let B₀ : ℝ→ℝ := fun t=>F.val (|t| *tau) x
  apply block_cusp _ _ a b A₀ B₀ (F.continuous.comp (continuous_const.prodMk (continuous_abs.mul continuous_const)))
    (F.continuous.comp ((continuous_abs.mul continuous_const).prodMk continuous_const))
    (by simpa [A₀] using (F.positive tau 0 htau.le (by rfl) (by linarith)).ne')
    (by simpa [B₀] using (F.positive 0 x (by rfl) hx.le (by linarith)).ne')
    (by simpa [B₀] using (F.positive tau x htau.le hx.le (by linarith)).ne')
  intro t ht
  have x' : sqsize (ga y (scale t a) (scale t⁻¹ b))=t⁻¹^2*sqsize (ga y a b) := by rw [gas y a b t ht,ss]
  have z' : sqsize (gb y (scale t a) (scale t⁻¹ b))=t^2*sqsize (gb y a b) := by rw [gbs y a b t ht,ss]
  have reg' : Reg y (scale t a) (scale t⁻¹ b) :=
    ⟨by rw [x']; exact mul_pos (sq_pos_of_ne_zero (inv_ne_zero ht)) reg.1,
     by rw [z']; exact mul_pos (sq_pos_of_ne_zero ht) reg.2⟩
  have HH:=hp _ _ reg'
  rw [fact,x',z',Real.sqrt_mul (sq_nonneg _),Real.sqrt_mul (sq_nonneg _),
    Real.sqrt_sq_eq_abs,Real.sqrt_sq_eq_abs] at HH
  let Q:=F.val tau (|t⁻¹| *x)
  have ht' := abs_pos.mpr ht
  have hQ : 0<Q := F.positive _ _ htau.le (mul_nonneg (abs_nonneg _) hx.le)
    (add_pos_of_pos_of_nonneg htau (mul_nonneg (abs_nonneg _) hx.le))
  have hA : 0<A₀ t:= F.positive _ _ htau.le (mul_nonneg ht'.le hz.le)
    (add_pos_of_pos_of_nonneg htau (mul_nonneg ht'.le hz.le))
  have hB : B₀ t=|t| *Q := by
    dsimp [B₀,Q]
    have f:=F.homogeneous |t| tau (|t⁻¹| *x) ht'.le htau.le (mul_nonneg (abs_nonneg _) hx.le)
    simpa [abs_inv,←mul_assoc,ht'.ne'] using f
  have h1 : ev (u y p) (scale t a) (scale t⁻¹ b)/Q + ev (v y p) (scale t a) (scale t⁻¹ b)/(A₀ t)=0 := HH
  field_simp [hQ.ne',hA.ne'] at h1
  have h2 : ev (u y p) (scale t a) (scale t⁻¹ b)*A₀ t+ev (v y p) (scale t a) (scale t⁻¹ b)*Q=0 := by
    simpa only [one_div,mul_zero,mul_comm Q] using h1
  rw [hB]
  calc
    _=|t| *(ev (u y p) (scale t a) (scale t⁻¹ b)*A₀ t+
      ev (v y p) (scale t a) (scale t⁻¹ b)*Q) := by ring
    _=0 := by rw [h2,mul_zero]

theorem rectangular_shape_iff_reg (F : PerspectiveShape) {tau β : ℝ} (htau : 0<tau) (hβ : 0<β)
   (hr : 0<r) (hn : 0<n) (y : Target n) (p : RP n r) :
    ShapeIntegral F tau y p ↔ Integral β y p := by
  constructor
  · intro h a b reg
    obtain ⟨a0,b0⟩:=shape_separate F htau y p h a b reg
    rw [tangent_eq,a0,b0]; simp
  · intro h a b _
    obtain ⟨u0,v0⟩:=((rectangular_integral_iff_decoupled hβ hr hn y p).mp h)
    rw [fact,u0,v0]; simp [ev]
theorem rectangular_hardclip_width_one_iff_constant {tau : ℝ} (htau : 0<tau) (hn : 0<n)
    (y : Target n) (p : RP n 1) :
    ShapeIntegral hardClip tau y p ↔ ∃ c : ℝ,p=MvPolynomial.C c :=
  (rectangular_shape_iff_reg hardClip htau (show (0:ℝ)<1 by norm_num) (by decide) hn y p).trans
    (hidden_width_one_integral_iff_constant (by norm_num) hn y p)
end SpecGFAudit.RectangularOriginal
