import SpecGFAudit.RegularizedScalarShears

/- New extension: two-axis nondegenerate positively homogeneous denominators, including
non-smooth hard clipping. No assumption of polynomiality or even differentiability of the shaper. -/
noncomputable section
open scoped BigOperators
namespace SpecGFAudit.CompactScalarShears
variable {r : ℕ}

structure PerspectiveShape where
  val : ℝ → ℝ → ℝ
  continuous : Continuous (fun z : ℝ×ℝ => val z.1 z.2)
  positive : ∀ x y : ℝ, 0≤x → 0≤y → 0<x+y → 0<val x y
  homogeneous : ∀ c x y : ℝ, 0≤c → 0≤x → 0≤y → val (c*x) (c*y) = c*val x y

def shapeTangent (F : PerspectiveShape) (tau y : ℝ) (p : P r) (a b : V r) : ℝ :=
  (∑ i, scale (dot a b-y) b i / F.val tau (len (scale (dot a b-y) b)) * ev (dA p i) a b)+
  (∑ i, scale (dot a b-y) a i / F.val tau (len (scale (dot a b-y) a)) * ev (dB p i) a b)
def IsShapeIntegral (F : PerspectiveShape) (tau y : ℝ) (p : P r) : Prop :=
  ∀ a b, RegularAt y a b → shapeTangent F tau y p a b=0
private theorem length_nonneg (a : V r) : 0≤len a := Real.sqrt_nonneg _
private theorem shape_factor (F : PerspectiveShape) (tau y : ℝ) (p : P r) (a b : V r) :
    shapeTangent F tau y p a b=
     (dot a b-y)/F.val tau (|dot a b-y| * len b)*ev (upper p) a b+
     (dot a b-y)/F.val tau (|dot a b-y| * len a)*ev (lower p) a b := by
  rw [ev_upper,ev_lower]; simp only [shapeTangent,len_scale,scale,Finset.mul_sum]
  congr 1 <;> apply Finset.sum_congr rfl <;> intro i _ <;> ring
private theorem shape_sep (F : PerspectiveShape) {tau y : ℝ} (htau : 0<tau)
    {p : P r} (hp : IsShapeIntegral F tau y p) (a b : V r) (reg : RegularAt y a b) :
    ev (upper p) a b=0 ∧ ev (lower p) a b=0 := by
  let e:=dot a b-y
  have he : e≠0 := sub_ne_zero.mpr reg.2.2
  let u := |e| * len a
  let v := |e| * len b
  have hu : 0<u := mul_pos (abs_pos.mpr he) (lt_of_le_of_ne (length_nonneg a) reg.1.symm)
  have hv : 0<v := mul_pos (abs_pos.mpr he) (lt_of_le_of_ne (length_nonneg b) reg.2.1.symm)
  let A : ℝ → ℝ := fun t => F.val tau (|t| * u)
  let B : ℝ → ℝ := fun t => F.val (|t| * tau) v
  have hA : Continuous A := F.continuous.comp (continuous_const.prodMk (continuous_abs.mul continuous_const))
  have hB : Continuous B := F.continuous.comp ((continuous_abs.mul continuous_const).prodMk continuous_const)
  have hA' : A 0 ≠ 0 := by simpa [A] using (F.positive tau 0 htau.le (by rfl) (by linarith)).ne'
  have hB' : B 0 ≠ 0 := by simpa [B] using (F.positive 0 v (by rfl) hv.le (by linarith)).ne'
  have horbit (t : ℝ) (ht : t≠0) :
      |t| * ev (upper p) (scale t a) (scale t⁻¹ b)*A t+
      ev (lower p) (scale t a) (scale t⁻¹ b)*B t=0 := by
    have ds : dot (scale t a) (scale t⁻¹ b)=dot a b := by
      simp only [dot,scale]; apply Finset.sum_congr rfl; intro i _; field_simp [ht]
    have hreg : RegularAt y (scale t a) (scale t⁻¹ b) :=
      ⟨by rw [len_scale]; exact mul_ne_zero (abs_ne_zero.mpr ht) reg.1,
       by rw [len_scale]; exact mul_ne_zero (abs_ne_zero.mpr (inv_ne_zero ht)) reg.2.1,
       by rw [ds]; exact reg.2.2⟩
    have h:=hp _ _ hreg
    rw [shape_factor,ds,len_scale,len_scale] at h
    have abt := abs_pos.mpr ht
    let q := F.val tau (|t⁻¹| * v)
    have hq : 0<q := F.positive tau _ htau.le (mul_nonneg (abs_nonneg _) hv.le)
        (add_pos_of_pos_of_nonneg htau (mul_nonneg (abs_nonneg _) hv.le))
    have hat : 0<A t := F.positive tau _ htau.le (mul_nonneg abt.le hu.le)
        (add_pos_of_pos_of_nonneg htau (mul_nonneg abt.le hu.le))
    have bq : B t=|t| * q := by
      dsimp [B,q]
      have z := F.homogeneous |t| tau (|t⁻¹| * v) abt.le htau.le (mul_nonneg (abs_nonneg _) hv.le)
      simpa [abs_inv,←mul_assoc,abt.ne'] using z
    have hq' : F.val tau (|dot a b-y| * (|t⁻¹| * len b))=q := by congr 1; dsimp [q,v,e]; ring
    have ha' : F.val tau (|dot a b-y| * (|t| * len a))=A t := by congr 1; dsimp [A,u,e]; ring
    rw [hq',ha'] at h
    have hz : e*((ev (upper p) (scale t a) (scale t⁻¹ b))*A t+
        (ev (lower p) (scale t a) (scale t⁻¹ b))*q)=0 := by
      field_simp [hq.ne',hat.ne'] at h; dsimp [e]; simpa only [mul_zero, one_div, mul_comm q] using h
    have hzz := (mul_eq_zero.mp hz).resolve_left he
    rw [bq]; calc
      _ = |t| * (ev (upper p) (scale t a) (scale t⁻¹ b)*A t+
        ev (lower p) (scale t a) (scale t⁻¹ b)*q) := by ring
      _=0 := by rw [hzz,mul_zero]
  obtain ⟨n,f,hf⟩ := relative_polynomial (upper p) a b
  obtain ⟨m,g,hg⟩ := relative_polynomial (lower p) a b
  let f' := Polynomial.X^m*f
  let g' := Polynomial.X^n*g
  have H (t : ℝ) (ht : t≠0) : |t| * f'.eval t * A t+g'.eval t*B t=0 := by
    simp only [f',g',Polynomial.eval_mul,Polynomial.eval_pow,Polynomial.eval_X,hf t ht,hg t ht]
    calc
      _ = t^m*t^n*(|t| * ev (upper p) (scale t a) (scale t⁻¹ b)*A t+
        ev (lower p) (scale t a) (scale t⁻¹ b)*B t) := by ring
      _ = 0 := by rw [horbit _ ht,mul_zero]
  have hf0 := SpecGFAudit.PolarSignedSeparation.abs_polynomial_separation A B hA hB hA' hB' f' g' H
  have one (x : V r) : scale 1 x = x := by funext i; simp [scale]
  have h0 := congrArg (Polynomial.eval (1:ℝ)) hf0
  have u0 : ev (upper p) a b=0 := by simpa [f',hf 1 one_ne_zero,one] using h0
  have hh:=horbit 1 one_ne_zero
  have b1 : B 1≠0 := by simpa [B] using (F.positive tau v htau.le hv.le (by linarith)).ne'
  simpa [one,u0,b1] using And.intro u0 hh

/-- Every admissible shaper on the positive quadrant induces the same invariant algebra. -/
theorem perspective_integral_iff_compact (F : PerspectiveShape) {tau : ℝ} (htau : 0<tau)
    (hr : 0<r) (y : ℝ) (p : P r) : IsShapeIntegral F tau y p ↔ IsIntegral y p := by
  constructor
  · intro h a b reg
    rw [tangent_eq,(shape_sep F htau h a b reg).1,(shape_sep F htau h a b reg).2]; ring
  · intro h a b _
    obtain ⟨u,v⟩ := (compact_integral_iff_shear_generators hr y p).mp h
    rw [shape_factor,u,v]; simp [ev]

def hardClip : PerspectiveShape where
  val := max
  continuous := continuous_fst.max continuous_snd
  positive := by intro x y hx hy h; by_cases hh : x≤y
                 · rw [max_eq_right hh]; linarith
                 · rw [max_eq_left (le_of_not_ge hh)]; linarith
  homogeneous := by intro c x y hc _ _; exact (mul_max_of_nonneg x y hc).symm

theorem hard_clip_integral_iff_SL2 {tau : ℝ} (htau : 0<tau) (hr : 0<r) (y : ℝ) (p : P r) :
  IsShapeIntegral hardClip tau y p ↔ SL2Invariant p :=
  (perspective_integral_iff_compact hardClip htau hr y p).trans (compact_integral_iff_SL2 hr y p)
end SpecGFAudit.CompactScalarShears
