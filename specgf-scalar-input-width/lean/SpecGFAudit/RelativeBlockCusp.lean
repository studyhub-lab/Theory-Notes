import SpecGFAudit.PolarSignedSeparation
import Mathlib.Algebra.MvPolynomial.PDeriv
import Mathlib.Algebra.Polynomial.Roots
noncomputable section
namespace SpecGFAudit.RelativeBlockCusp
variable {ι κ : Type*}

abbrev BP (ι κ : Type*) := MvPolynomial (ι ⊕ κ) ℝ
def ev (p : BP ι κ) (a : ι→ℝ) (b : κ→ℝ) : ℝ := MvPolynomial.eval (Sum.elim a b) p
def scale {σ : Type*} (t : ℝ) (a : σ → ℝ) : σ → ℝ := fun i => t*a i

/-- Polynomial restriction for two blocks with unrelated index sets; r vs r*n is allowed. -/
theorem along (p : BP ι κ) (a : ι→ℝ) (b : κ→ℝ) : ∃ (n : ℕ) (q : Polynomial ℝ),
    ∀ t : ℝ, t≠0 → q.eval t = t^n * ev p (scale t a) (scale t⁻¹ b) := by
  induction p using MvPolynomial.induction_on with
  | C c => exact ⟨0,Polynomial.C c,fun t ht => by simp [ev]⟩
  | add p q hp hq =>
    obtain ⟨n,F,hF⟩ := hp; obtain ⟨m,G,hG⟩ := hq
    refine ⟨n+m,Polynomial.X^m * F+Polynomial.X^n * G,?_⟩
    intro t ht
    simp only [Polynomial.eval_add,Polynomial.eval_mul,Polynomial.eval_pow,Polynomial.eval_X,hF t ht,hG t ht,pow_add,ev,map_add]
    ring
  | mul_X p i hp =>
    obtain ⟨n,F,hF⟩ := hp
    cases i with
    | inl i =>
      refine ⟨n,F*(Polynomial.X*Polynomial.C (a i)),?_⟩
      intro t ht
      simp only [Polynomial.eval_mul,Polynomial.eval_X,Polynomial.eval_C,hF t ht,ev,map_mul,MvPolynomial.eval_X,Sum.elim_inl,scale]
      ring
    | inr i =>
      refine ⟨n+1,F*Polynomial.C (b i),?_⟩
      intro t ht
      simp only [Polynomial.eval_mul,Polynomial.eval_C,hF t ht,ev,map_mul,MvPolynomial.eval_X,Sum.elim_inr,scale,pow_succ]
      field_simp [ht]

/-- Exact separation with unequal-width physical blocks whenever their true contractions
obey the displayed single coupled identity along the actual product-preserving orbit. -/
theorem block_cusp (u v : BP ι κ) (a : ι→ℝ) (b : κ→ℝ) (A B : ℝ→ℝ)
    (hA : Continuous A) (hB : Continuous B) (hA0 : A 0≠0) (hB0 : B 0≠0) (hB1 : B 1≠0)
    (orbit : ∀ t : ℝ, t≠0 → |t| * ev u (scale t a) (scale t⁻¹ b)*A t+
      ev v (scale t a) (scale t⁻¹ b)*B t=0) :
    ev u a b=0 ∧ ev v a b=0 := by
  obtain ⟨n,f,hf⟩ := along u a b
  obtain ⟨m,g,hg⟩ := along v a b
  let f' := Polynomial.X^m*f
  let g' := Polynomial.X^n*g
  have H (t : ℝ) (ht : t≠0) : |t| * f'.eval t * A t+g'.eval t*B t=0 := by
    simp only [f',g',Polynomial.eval_mul,Polynomial.eval_pow,Polynomial.eval_X,hf t ht,hg t ht]
    calc
      _=t^m*t^n*(|t| * ev u (scale t a) (scale t⁻¹ b)*A t+
        ev v (scale t a) (scale t⁻¹ b)*B t) := by ring
      _=0 := by rw [orbit _ ht,mul_zero]
  have hf0 := SpecGFAudit.PolarSignedSeparation.abs_polynomial_separation A B hA hB hA0 hB0 f' g' H
  have oa : scale 1 a = a := by funext i; simp [scale]
  have ob : scale 1 b = b := by funext i; simp [scale]
  have h0 := congrArg (Polynomial.eval (1:ℝ)) hf0
  have hu0 : ev u a b=0 := by simpa [f',hf 1 one_ne_zero,oa,ob] using h0
  have hh:=orbit 1 one_ne_zero
  simp only [inv_one,abs_one,one_mul,oa,ob,hu0,zero_mul,zero_add] at hh
  exact ⟨hu0,(mul_eq_zero.mp hh).resolve_right hB1⟩
end SpecGFAudit.RelativeBlockCusp
