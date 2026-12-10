import AttentionCycle.Basin
import Mathlib.Analysis.SpecificLimits.Basic
noncomputable section
open Filter Topology
namespace AttentionCycle
private theorem real_tail_error {v w : Vec} {z b : ℝ} (t : tail z b v)
    (hw : unit w) (hw' : 1/2≤w.2) (hwz : w.1=z*w.2) (hz : |z|≤2) :
    dist v w≤13*b := by
  obtain ⟨hu,hv,hd⟩:=t
  unfold unit at hu hw
  have hx : |v.1|≤1 := by rw [abs_le]; constructor <;> nlinarith [sq_nonneg v.2]
  have hy : |v.2|≤1 := by rw [abs_le]; constructor <;> nlinarith [sq_nonneg v.1]
  have b0 := (abs_nonneg _).trans hd
  have he : |v.1-z*v.2|≤b := by
    have H := mul_le_mul hd hy (abs_nonneg v.2) b0
    rw [← abs_mul] at H
    have E : (v.1/v.2-z)*v.2=v.1-z*v.2 := by field_simp
    simpa only [E,mul_one] using H
  have he' : |z*v.2-v.1|≤b := by rwa [abs_sub_comm]
  have hsum : |z*v.2+v.1|≤3 := by
    apply (abs_add_le _ _).trans; rw [abs_mul]
    have H := mul_le_mul hz hy (abs_nonneg _) (by norm_num : (0:ℝ)≤2)
    linarith
  have hp := mul_le_mul he' hsum (abs_nonneg _) b0
  rw [← abs_mul] at hp
  have E : (z*v.2-v.1)*(z*v.2+v.1)=(v.2-w.2)*((v.2+w.2)*(1+z^2)) := by
    rw [hwz] at hw; nlinarith
  rw [E,abs_mul,abs_of_nonneg (by positivity : 0≤(v.2+w.2)*(1+z^2))] at hp
  have hl : (1/2:ℝ)≤(v.2+w.2)*(1+z^2) := by nlinarith [mul_nonneg (show 0≤v.2+w.2 by linarith) (sq_nonneg z)]
  have yerr : |v.2-w.2| ≤ 6*b := by nlinarith [mul_le_mul_of_nonneg_left hl (abs_nonneg (v.2-w.2))]
  have E' : v.1-w.1=(v.1-z*v.2)+z*(v.2-w.2) := by rw [hwz]; ring
  rw [Prod.dist_eq,max_le_iff,Real.dist_eq,Real.dist_eq]
  refine ⟨?_,by linarith⟩
  rw [E']; apply (abs_add_le _ _).trans; rw [abs_mul]
  have H := mul_le_mul hz yerr (abs_nonneg _) (by norm_num : (0:ℝ)≤2); linarith
private theorem real_pre_error {v : Vec} {b : ℝ} (t : prebox b v) (hb : b≤1/1000) :
    dist v axis≤b/1000 := by
  simpa only [axis,Prod.dist_eq,max_le_iff,Real.dist_eq,sub_zero] using prefix_bounds hb t
private theorem state_error {s : State} {w : Vec} {z b : ℝ} (H : box z b s) (hb : b≤1/1000)
    (hw : unit w) (hw' : 1/2≤w.2) (hwz : w.1=z*w.2) (hz : |z|≤2) :
    dist s (axis,axis,w)≤13*b := by
  obtain ⟨p,q,k⟩:=H
  have hb0 := (abs_nonneg _).trans k.2.2
  have H1:=real_pre_error p hb; have H2:=real_pre_error q hb; have H3:=real_tail_error k hw hw' hwz hz
  change max (dist s.1 axis) (max (dist s.2.1 axis) (dist s.2.2 w)) ≤ _
  rw [max_le_iff,max_le_iff]; exact ⟨by linarith,by linarith,H3⟩
theorem converges {s : State} {b : ℝ} (H : box (-3/4) b s) (hb : b≤1/1000) (b0 : 0≤b) :
    Tendsto (fun n : ℕ => step^[2*n] s) atTop (𝓝 orbitA) ∧
    Tendsto (fun n : ℕ => step^[2*n+1] s) atTop (𝓝 orbitB) := by
  have hz := tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0:ℝ)≤4/5) (by norm_num : (4/5:ℝ)<1)
  have HB (n : ℕ) : (4/5:ℝ)^n*b≤1/1000 := (mul_le_of_le_one_left b0 (pow_le_one₀ (by norm_num) (by norm_num))).trans hb
  constructor
  · apply tendsto_iff_dist_tendsto_zero.mpr
    apply squeeze_zero (fun _ => dist_nonneg) (fun n => state_error (w:=((-3/5,4/5):Vec)) (all_layers hb b0 H n).1 (HB n) (by norm_num [unit]) (by norm_num) (by norm_num) (by norm_num))
    simpa using (hz.mul_const b).const_mul 13
  · apply tendsto_iff_dist_tendsto_zero.mpr
    apply squeeze_zero (fun _ => dist_nonneg) (fun n => state_error (w:=((-4/5,3/5):Vec)) (all_layers hb b0 H n).2 (by linarith [HB n]) (by norm_num [unit]) (by norm_num) (by norm_num) (by norm_num))
    simpa using ((hz.mul_const b).const_mul (2/5:ℝ)).const_mul 13
def legal (s : State) := unit s.1 ∧ unit s.2.1 ∧ unit s.2.2
theorem genuine_neighborhood {s : State} (hs : legal s) (hh : dist s orbitA < 1/10000000) :
    box (-3/4) (1/1000) s := by
  simp only [orbitA,axis,Prod.dist_eq,max_lt_iff,Real.dist_eq,sub_zero] at hh
  obtain ⟨⟨hx,hy⟩,⟨kx,ky⟩,tx,ty⟩:=hh
  obtain ⟨ua,ub,uk⟩:=hs
  rw [abs_lt] at hx kx tx ty
  have Y0 : 0<s.2.2.2 := by linarith [ty.1]
  refine ⟨⟨ua,by linarith [hx.1],by linarith⟩,⟨ub,by linarith [kx.1],by linarith⟩,uk,Y0,?_⟩
  rw [abs_le]; constructor
  · have H : -3/4-1/1000≤s.2.2.1/s.2.2.2 := (le_div_iff₀ Y0).mpr (by linarith [ty.1,tx.1]); linarith
  · have H : s.2.2.1/s.2.2.2≤ -3/4+1/1000 := (div_le_iff₀ Y0).mpr (by linarith [ty.2,tx.2]); linarith

theorem any_prescribed_step {h : ℝ} (h0 : 0<h) :
    ∃ l c u : ℝ, l>u ∧ u>0 ∧ c≠0 ∧
     layer h l c u orbitA=orbitB ∧ layer h l c u orbitB=orbitA ∧
     ∀ s : State, legal s → dist s orbitA < 1/10000000 →
       Tendsto (fun n : ℕ => (layer h l c u)^[2*n] s) atTop (𝓝 orbitA) ∧
       Tendsto (fun n : ℕ => (layer h l c u)^[2*n+1] s) atTop (𝓝 orbitB) := by
  refine ⟨21/h,3*shear/h,3/h,by apply div_lt_div_of_pos_right _ h0; norm_num,by positivity,by simp [shear,ne_of_gt h0],?_⟩
  rw [scale_layer (ne_of_gt h0)]
  exact ⟨step_A,step_B,fun _ hs hh => converges (genuine_neighborhood hs hh) (by norm_num) (by norm_num)⟩
end AttentionCycle
