import AttentionCycle.Estimates
noncomputable section
namespace AttentionCycle
private theorem two_bounds {a b δ : ℝ} (ha : |a|≤δ/1000) (hb : |b|≤δ/1000) :
    |a+b|≤2*δ/1000 := (abs_add_le a b).trans (by linarith)
private theorem proj_tail {X Y r zp k b : ℝ} (r0 : 0<r) (hy : 19/10 ≤ r*Y) (hk : 0≤k*b)
    (hn : |r*X-zp*(r*Y)| ≤ k*b*(19/10)) : tail zp (k*b) (normalize X Y) := by
  have Y0 : 0<Y := by by_contra! h; nlinarith [mul_nonpos_of_nonneg_of_nonpos (le_of_lt r0) h]
  have n0 : 0<norm2 X Y := Y0.trans_le (y_le_norm X Y)
  refine ⟨normalized_unit n0,div_pos Y0 n0,?_⟩
  change |(X/norm2 X Y)/(Y/norm2 X Y)-zp|≤k*b
  have hident : (X/norm2 X Y)/(Y/norm2 X Y)-zp=(r*X-zp*(r*Y))/(r*Y) := by field_simp
  rw [hident,abs_div,abs_of_pos (mul_pos r0 Y0),div_le_iff₀ (mul_pos r0 Y0)]
  exact hn.trans (mul_le_mul_of_nonneg_left hy hk)
theorem transport {s : State} {z0 zp b α k : ℝ}
    (hb : b≤1/1000) (h0 : 0≤b) (hk : 1/5≤k)
    (hc : (2*α+92/1000) ≤ k*(19/10)) (hs : |shear-zp|≤16)
    (hc0 : |z0|≤7/5)
    (hg : ∀ z r : ℝ, |z-z0|≤b → 0<r → r^2=1+z^2 → |g z r-zp|≤α*b)
    (H : box z0 b s) : box zp (k*b) (step s) := by
  obtain ⟨pa,pb,ht,hv,htz⟩:=H
  obtain ⟨P,Q⟩:=prefix_step hb h0 hk pa pb
  obtain ⟨ax,ay⟩:=prefix_bounds hb pa; obtain ⟨bx,by'⟩:=prefix_bounds hb pb
  refine ⟨P,Q,?_⟩
  let r := 1/s.2.2.2
  let z := s.2.2.1/s.2.2.2
  have r0 : 0<r := one_div_pos.mpr hv
  have he : r^2=1+z^2 := by dsimp [r,z]; field_simp; unfold unit at ht; linarith
  have gz := hg z r htz r0 he
  have zr : |z|≤3/2 := calc
    |z|=|(z-z0)+z0| := by ring_nf
    _ ≤ |z-z0|+|z0| := abs_add_le _ _
    _ ≤ _ := by linarith
  have r2 : r≤2 := by nlinarith [sq_le_sq' (abs_le.mp zr).1 (abs_le.mp zr).2]
  let X := s.2.2.1+7*(s.1.1+s.2.1.1+s.2.2.1)+shear*(s.1.2+s.2.1.2+s.2.2.2)
  let Y := s.1.2+s.2.1.2+2*s.2.2.2
  have layer_tail : (step s).2.2=normalize X Y := by simp only [step,layer,val,X,Y]; congr 1 <;> ring
  have rY : r*Y=2+r*(s.1.2+s.2.1.2) := by dsimp [r,Y]; field_simp; ring
  have rX : r*X-zp*(r*Y)=2*(g z r-zp)+r*(7*((s.1.1-1)+(s.2.1.1-1))+(shear-zp)*(s.1.2+s.2.1.2)) := by
    dsimp [X,Y,g,z,r]; field_simp; ring
  have ha := two_bounds ax bx
  have hy := two_bounds ay by'
  have hsmall : |r*(s.1.2+s.2.1.2)| ≤ 2*(2*b/1000) := by
    rw [abs_mul,abs_of_pos r0]; exact mul_le_mul r2 hy (abs_nonneg _) (by norm_num)
  have hy0 : 19/10≤r*Y := by rw [rY]; linarith [(abs_le.mp hsmall).1]
  have hpert : |7*((s.1.1-1)+(s.2.1.1-1))+(shear-zp)*(s.1.2+s.2.1.2)|≤46*b/1000 := by
    apply (abs_add_le _ _).trans; rw [abs_mul,abs_mul,abs_of_pos (by norm_num : (0:ℝ)<7)]
    have hu := mul_le_mul hs hy (abs_nonneg _) (by norm_num : (0:ℝ)≤16); linarith
  rw [layer_tail]
  apply proj_tail r0 hy0 (mul_nonneg (by linarith) h0)
  rw [rX]; apply (abs_add_le _ _).trans
  rw [abs_mul,abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2),abs_of_pos r0]
  have hu := mul_le_mul r2 hpert (abs_nonneg _) (by norm_num : (0:ℝ)≤2)
  nlinarith [mul_nonneg (sub_nonneg.mpr hc) h0]
theorem step_A_box {b : ℝ} (hb : b≤1/1000) (h0 : 0≤b) {s : State} (H : box (-3/4) b s) :
    box (-4/3) ((2/5)*b) (step s) :=
  transport (α:=1/4) hb h0 (by norm_num) (by norm_num) (by norm_num [shear]) (by norm_num)
    (fun _ _ hz hr he => g_A hb hz hr he) H
theorem step_B_box {b : ℝ} (hb : b≤1/1000) (h0 : 0≤b) {s : State} (H : box (-4/3) b s) :
    box (-3/4) (2*b) (step s) :=
  transport (α:=17/10) hb h0 (by norm_num) (by norm_num) (by norm_num [shear]) (by norm_num)
    (fun _ _ hz hr he => g_B hb hz hr he) H
theorem two_step_box {b : ℝ} (hb : b≤1/1000) (h0 : 0≤b) {s : State} (H : box (-3/4) b s) :
    box (-3/4) ((4/5)*b) (step (step s)) := by
  convert step_B_box (by linarith) (by positivity) (step_A_box hb h0 H) using 1; ring_nf
theorem all_layers {b : ℝ} (hb : b≤1/1000) (h0 : 0≤b) {s : State} (H : box (-3/4) b s) (n : ℕ) :
    box (-3/4) ((4/5)^n*b) (step^[2*n] s) ∧
    box (-4/3) ((2/5)*((4/5)^n*b)) (step^[2*n+1] s) := by
  have hb' (i : ℕ) : (4/5:ℝ)^i*b≤1/1000 := (mul_le_of_le_one_left h0 (pow_le_one₀ (by norm_num) (by norm_num))).trans hb
  have h (i : ℕ) : box (-3/4) ((4/5)^i*b) (step^[2*i] s) := by
    induction i with
    | zero => simpa using H
    | succ i ih =>
        have ht:=two_step_box (hb' i) (by positivity) ih
        rw [Nat.mul_succ, Nat.add_comm (2*i) 2, Function.iterate_add_apply]
        convert ht using 1; ring
  refine ⟨h n,?_⟩
  simpa only [Function.iterate_succ_apply'] using step_A_box (hb' n) (by positivity) (h n)
end AttentionCycle
