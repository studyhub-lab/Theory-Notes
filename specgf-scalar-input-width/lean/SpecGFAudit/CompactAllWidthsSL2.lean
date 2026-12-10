import SpecGFAudit.CompactFiniteShears
noncomputable section
namespace SpecGFAudit.CompactScalarShears
variable {r : ℕ}
/-- One row after applying a 2×2 left matrix to the two r-dimensional factors. -/
def mix (c d : ℝ) (a b : V r) : V r := fun i => c*a i+d*b i
def SL2Invariant (p : P r) : Prop :=
  ∀ (A B C D : ℝ), A*D-B*C=1 → ∀ a b : V r,
    ev p (mix A B a b) (mix C D a b)=ev p a b

/-- LU decomposition with a nonzero lower left pivot, no normalized-gradient replacement. -/
private theorem nonzero_pivot_action (hr : 0<r) {y : ℝ} {p : P r} (hp : IsIntegral y p)
    (A B C D : ℝ) (h : A*D-B*C=1) (hc : C≠0) (a b : V r) :
    ev p (mix A B a b) (mix C D a b)=ev p a b := by
  let z := (D-1)/C
  let x := (A-1)/C
  let c := slide a b z
  let d := slide b c C
  have hd : d = mix C D a b := by
    funext i; dsimp [d,c,z,slide,mix]; field_simp [hc]; ring
  have hc' : slide c d x=mix A B a b := by
    funext i; rw [hd]
    dsimp [c,z,x,slide,mix]; field_simp [hc]; nlinarith only [congrArg (fun z : ℝ => b i * z) h]
  have Z := (integral_finite_shears hr hp a b z).1
  have Y := (integral_finite_shears hr hp c b C).2
  have X := (integral_finite_shears hr hp c d x).1
  calc
    _ = ev p (slide c d x) d := by rw [hc',hd]
    _ = ev p c d := X
    _ = ev p c b := Y
    _ = ev p a b := Z

/-- Original compact flow on the maximal-rank domain at a single target iff invariance
under every real determinant-one 2×2 left action on the two rows, for all widths r>0. -/
theorem compact_integral_iff_SL2 (hr : 0<r) (y : ℝ) (p : P r) :
    IsIntegral y p ↔ SL2Invariant p := by
  constructor
  · intro hp A B C D h a b
    by_cases hc : C=0
    · subst C
      have ha : A≠0 := by intro hz; rw [hz] at h; simp at h
      have h' : A*(D+B)-B*A=1 := by nlinarith
      have J := nonzero_pivot_action hr hp A B A (D+B) h' ha a b
      have K := (integral_finite_shears hr hp (mix A B a b) (mix 0 D a b) 1).2
      have he : slide (mix 0 D a b) (mix A B a b) 1=mix A (D+B) a b := by
        funext i; dsimp [slide,mix]; ring
      rw [he] at K
      exact K.symm.trans J
    · exact nonzero_pivot_action hr hp A B C D h hc a b
  · intro h
    apply (finite_shears_iff_integral hr p y).mp
    intro a b t
    constructor
    · have u : mix 1 t a b=slide a b t := by funext i; simp [mix,slide]
      have l : mix 0 1 a b=b := by funext i; simp [mix]
      simpa only [u,l] using h 1 t 0 1 (by ring) a b
    · have u : mix 1 0 a b=a := by funext i; simp [mix]
      have l : mix t 1 a b=slide b a t := by funext i; simp [mix,slide,add_comm]
      simpa only [u,l] using h 1 0 t 1 (by ring) a b
end SpecGFAudit.CompactScalarShears
