import AttentionCycle.Attractor
import Mathlib.Analysis.SpecialFunctions.Exp
noncomputable section
open Filter Topology
namespace AttentionCycle
abbrev Mat := Vec × Vec
def mv (M : Mat) (v : Vec) : Vec := (M.1.1*v.1+M.1.2*v.2,M.2.1*v.1+M.2.2*v.2)
def dot (v w : Vec) : ℝ := v.1*w.1+v.2*w.2
def ew (Q K : Mat) (v w : Vec) : ℝ := Real.exp (dot (mv Q v) (mv K w))
def original (h : ℝ) (Q K V : Mat) (s : State) : State :=
  let a:=s.1; let b:=s.2.1; let c:=s.2.2
  let A:=mv V a; let B:=mv V b; let C:=mv V c
  let aa:=ew Q K a a
  let ba:=ew Q K b a; let bb:=ew Q K b b
  let ca:=ew Q K c a; let cb:=ew Q K c b; let cc:=ew Q K c c
  (normalize (a.1+h*(aa*A.1)/aa) (a.2+h*(aa*A.2)/aa),
   normalize (b.1+h*(ba*A.1+bb*B.1)/(ba+bb)) (b.2+h*(ba*A.2+bb*B.2)/(ba+bb)),
   normalize (c.1+h*(ca*A.1+cb*B.1+cc*C.1)/(ca+cb+cc))
             (c.2+h*(ca*A.2+cb*B.2+cc*C.2)/(ca+cb+cc)))
def O : Mat := ((0,0),(0,0))
def upper (l c u : ℝ) : Mat := ((l,c),(0,u))
theorem original_uniform (h l c u : ℝ) : original h O O (upper l c u)=layer h l c u := by
  funext s
  simp [original,O,ew,dot,mv,upper,layer,val]
  ring_nf
  simp
def trans (M : Mat) : Mat := ((M.1.1,M.2.1),(M.1.2,M.2.2))
def mm (A B : Mat) : Mat := ((dot A.1 (trans B).1,dot A.1 (trans B).2),
                             (dot A.2 (trans B).1,dot A.2 (trans B).2))
theorem upper_nonnormal {l c u : ℝ} (hc : c≠0) : mm (upper l c u) (trans (upper l c u)) ≠ mm (trans (upper l c u)) (upper l c u) := by
  intro eq; have h:=congrArg (fun M : Mat=>M.1.1) eq
  simp [mm,dot,trans,upper] at h
  exact hc h
theorem raw_three_token_attractor (h : ℝ) (h0 : 0<h) :
    ∃ l c u : ℝ, l>u ∧ u>0 ∧ mm (upper l c u) (trans (upper l c u))≠mm (trans (upper l c u)) (upper l c u) ∧
    let F:=original h O O (upper l c u)
    orbitA≠orbitB ∧ F orbitA=orbitB ∧ F orbitB=orbitA ∧
      ∀ s : State, legal s → dist s orbitA < 1/10000000 →
       Tendsto (fun n : ℕ => F^[2*n] s) atTop (𝓝 orbitA) ∧
       Tendsto (fun n : ℕ => F^[2*n+1] s) atTop (𝓝 orbitB) := by
  obtain ⟨l,c,u,hl,hu,hc,hA,hB,basin⟩:=any_prescribed_step h0
  refine ⟨l,c,u,hl,hu,upper_nonnormal hc,?_⟩
  dsimp only; rw [original_uniform]
  exact ⟨least_two.1,hA,hB,basin⟩
end AttentionCycle
