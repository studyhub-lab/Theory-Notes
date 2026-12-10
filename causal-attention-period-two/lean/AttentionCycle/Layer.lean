import Mathlib.Data.Real.Sqrt
import Mathlib.Tactic
noncomputable section
namespace AttentionCycle
abbrev Vec := ℝ × ℝ
abbrev State := Vec × Vec × Vec
def unit (v : Vec) : Prop := v.1^2+v.2^2=1
def norm2 (x y : ℝ) := Real.sqrt (x^2+y^2)
def normalize (x y : ℝ) : Vec := (x/norm2 x y,y/norm2 x y)
def val (l c u : ℝ) (p : Vec) : Vec := (l*p.1+c*p.2,u*p.2)
-- Each zero-logit causal softmax is uniform on exactly its admitted prefix.
def layer (h l c u : ℝ) (s : State) : State :=
  let a := s.1
  let b := s.2.1
  let k := s.2.2
  let A := val l c u a
  let B := val l c u b
  let K := val l c u k
  (normalize (a.1+h*A.1) (a.2+h*A.2),
   normalize (b.1+h/2*(A.1+B.1)) (b.2+h/2*(A.2+B.2)),
   normalize (k.1+h/3*(A.1+B.1+K.1)) (k.2+h/3*(A.2+B.2+K.2)))
def shear : ℝ := -85/6
def step := layer 3 7 shear 1
def axis : Vec := (1,0)
def orbitA : State := (axis,axis,(-3/5,4/5))
def orbitB : State := (axis,axis,(-4/5,3/5))
theorem step_A : step orbitA = orbitB := by
  norm_num [step,layer,val,shear,orbitA,orbitB,axis,normalize,norm2,Real.sqrt_div]
theorem step_B : step orbitB = orbitA := by
  norm_num [step,layer,val,shear,orbitA,orbitB,axis,normalize,norm2,Real.sqrt_div]
theorem least_two : orbitA ≠ orbitB ∧ step (step orbitA) = orbitA ∧ step (step orbitB) = orbitB := by
  refine ⟨?_,by rw [step_A,step_B],by rw [step_B,step_A]⟩
  norm_num [orbitA,orbitB]
theorem scale_layer {h : ℝ} (hh : h ≠ 0) :
    layer h (21/h) (3*shear/h) (3/h) = step := by
  funext s
  simp only [layer,step,val]
  congr 2 <;> (first | rfl | (congr 1 <;> field_simp <;> ring))
theorem norm_sq (x y : ℝ) : (norm2 x y)^2=x^2+y^2 :=
  Real.sq_sqrt (by positivity)
theorem norm_nonneg (x y : ℝ) : 0 ≤ norm2 x y := Real.sqrt_nonneg _
theorem normalized_unit {x y : ℝ} (h : 0 < norm2 x y) : unit (normalize x y) := by
  unfold unit normalize
  dsimp only
  field_simp
  nlinarith [norm_sq x y]
theorem x_le_norm (x y : ℝ) : x ≤ norm2 x y := by
  nlinarith [norm_sq x y,norm_nonneg x y,sq_nonneg y]
theorem y_le_norm (x y : ℝ) : y ≤ norm2 x y := by
  nlinarith [norm_sq x y,norm_nonneg x y,sq_nonneg x]
end AttentionCycle
