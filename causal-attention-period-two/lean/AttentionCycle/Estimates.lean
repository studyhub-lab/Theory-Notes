import AttentionCycle.Layer
noncomputable section
namespace AttentionCycle
def prebox (b : ℝ) (v : Vec) : Prop := unit v ∧ 0<v.1 ∧ |v.2|≤b/1000
def tail (z b : ℝ) (v : Vec) : Prop := unit v ∧ 0<v.2 ∧ |v.1/v.2-z|≤b
def box (z b : ℝ) (s : State) : Prop := prebox b s.1 ∧ prebox b s.2.1 ∧ tail z b s.2.2

theorem prefix_bounds {b : ℝ} {v : Vec} (hb : b≤1/1000) (p : prebox b v) :
    |v.1-1|≤b/1000 ∧ |v.2|≤b/1000 := by
  rcases p with ⟨hu,hx,hy⟩; unfold unit at hu
  have ha := abs_nonneg v.2
  have hs := sq_abs v.2
  have hx' : v.1≤1 := by nlinarith [sq_nonneg v.2]
  have hy2 : v.2^2≤b/1000 := by nlinarith [mul_nonneg ha (show 0≤1-|v.2| by linarith)]
  rw [abs_of_nonpos (by linarith)] 
  exact ⟨by nlinarith [mul_nonneg (le_of_lt hx) (sub_nonneg.mpr hx')],hy⟩
theorem prefix_raw {x y b k : ℝ} (b0 : 0 ≤ b) (hx : 20≤x) (hy : |y|≤4*b/1000)
    (hk : 1/5 ≤ k) : prebox (k*b) (normalize x y) := by
  have hn := x_le_norm x y
  have hn0 : 0<norm2 x y := by linarith
  refine ⟨normalized_unit hn0, div_pos (by linarith) hn0, ?_⟩
  change |y / norm2 x y| ≤ _
  rw [abs_div,abs_of_pos hn0,div_le_iff₀ hn0]
  have hkb : 1/5*b ≤ k*b := mul_le_mul_of_nonneg_right hk b0
  nlinarith [mul_nonneg (show 0≤k*b by linarith) (show 0 ≤ norm2 x y-20 by linarith)]
theorem prefix_step {b k : ℝ} {s : State} (hb : b≤1/1000) (b0 : 0≤b) (hk : 1/5≤k)
    (pa : prebox b s.1) (pb : prebox b s.2.1) :
    prebox (k*b) (step s).1 ∧ prebox (k*b) (step s).2.1 := by
  obtain ⟨ax,ay⟩ := prefix_bounds hb pa; obtain ⟨bx,by'⟩ := prefix_bounds hb pb
  rw [abs_le] at ax ay bx by'
  simp only [step,layer,shear,val]
  constructor
  · apply prefix_raw b0 _ _ hk
    · linarith [ax.1,ay.2]
    · rw [abs_le]; constructor <;> linarith [ay.1,ay.2]
  · apply prefix_raw b0 _ _ hk
    · linarith [ax.1,bx.1,ay.2,by'.2]
    · rw [abs_le]; constructor <;> linarith [ay.1,ay.2,by'.1,by'.2]

def g (z r : ℝ) := 4*z+7*r+shear/2
theorem g_A {z r b : ℝ} (hb : b≤1/1000) (hz : |z-(-3/4)|≤b)
    (hr : 0<r) (he : r^2=1+z^2) : |g z r-(-4/3)|≤(1/4)*b := by
  have ha := abs_nonneg (z-(-3/4))
  have b0 : 0≤b := ha.trans hz
  have hd := sq_le_sq' (abs_le.mp hz).1 (abs_le.mp hz).2
  have hc : -3/5*z+4/5 ≤ r := by
    nlinarith [sq_nonneg (4*z+3)]
  have H := sq_nonneg (r-5/4)
  have H2 := mul_nonneg b0 (show 0≤1/1000-b by linarith)
  rw [abs_le] at hz ⊢; unfold g shear; constructor <;> nlinarith [hz.1,hz.2]
theorem g_B {z r b : ℝ} (hb : b≤1/1000) (hz : |z-(-4/3)|≤b)
    (hr : 0<r) (he : r^2=1+z^2) : |g z r-(-3/4)|≤(17/10)*b := by
  have ha := abs_nonneg (z-(-4/3))
  have b0 : 0≤b := ha.trans hz
  have hd := sq_le_sq' (abs_le.mp hz).1 (abs_le.mp hz).2
  have hc : -4/5*z+3/5 ≤ r := by
    nlinarith [sq_nonneg (3*z+4)]
  have H := sq_nonneg (r-5/3)
  have H2 := mul_nonneg b0 (show 0≤1/1000-b by linarith)
  rw [abs_le] at hz ⊢; unfold g shear; constructor <;> nlinarith [hz.1,hz.2]

end AttentionCycle
