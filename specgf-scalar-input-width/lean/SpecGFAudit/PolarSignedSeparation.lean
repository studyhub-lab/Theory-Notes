import Mathlib.Topology.Algebra.Polynomial
import Mathlib.Algebra.Polynomial.Div
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
noncomputable section
namespace SpecGFAudit.PolarSignedSeparation
private theorem right_zero {f : ℝ → ℝ} (hf : Continuous f) (h : ∀ t, 0<t → f t=0) : f 0=0 := by
  have e : Set.EqOn f (fun _=>0) (Set.Ioi 0) := fun x hx => h x hx
  exact e.closure hf continuous_const (by simp)
private theorem left_zero {f : ℝ → ℝ} (hf : Continuous f) (h : ∀ t, t<0 → f t=0) : f 0=0 := by
  have e : Set.EqOn f (fun _=>0) (Set.Iio 0) := fun x hx => h x hx
  exact e.closure hf continuous_const (by simp)

/-- Opposite cusp slopes cannot be masked by a nonzero rational function, even if
the weight functions are merely continuous and nonzero at 0. -/
theorem abs_polynomial_separation (A B : ℝ → ℝ) (hA : Continuous A) (hB : Continuous B)
    (ha : A 0 ≠ 0) (hb : B 0 ≠ 0) (f g : Polynomial ℝ)
    (H : ∀ t : ℝ, t≠0 → |t| * f.eval t * A t + g.eval t * B t=0) : f=0 := by
  generalize hn : f.natDegree=n
  induction n using Nat.strong_induction_on generalizing f g with
  | h n IH =>
    by_contra hnF
    have z := right_zero (((continuous_abs.mul f.continuous).mul hA).add (g.continuous.mul hB))
      (fun t ht => H t ht.ne')
    change |(0:ℝ)| * f.eval 0 * A 0+g.eval 0*B 0=0 at z
    have gz : g.coeff 0=0 := by rw [Polynomial.coeff_zero_eq_eval_zero]; simpa [hb] using z
    obtain ⟨G,hG⟩ := Polynomial.X_dvd_iff.mpr gz
    have H' (t : ℝ) (ht : t≠0) : |t| * f.eval t*A t+t*G.eval t*B t=0 := by
      simpa only [hG,Polynomial.eval_mul,Polynomial.eval_X] using H t ht
    have zp := right_zero ((f.continuous.mul hA).add (G.continuous.mul hB)) (by
      intro t ht
      have z := H' t ht.ne'; rw [abs_of_pos ht] at z
      apply (mul_eq_zero.mp (show t * (f.eval t*A t+G.eval t*B t)=0 by ring_nf at z ⊢; exact z)).resolve_left ht.ne')
    have zn := left_zero (((f.continuous.mul hA).neg).add (G.continuous.mul hB)) (by
      intro t ht
      have z := H' t ht.ne; rw [abs_of_neg ht] at z
      apply (mul_eq_zero.mp (show t * (-(f.eval t*A t)+G.eval t*B t)=0 by ring_nf at z ⊢; exact z)).resolve_left ht.ne)
    change f.eval 0 * A 0+G.eval 0*B 0=0 at zp
    change -(f.eval 0*A 0)+G.eval 0*B 0=0 at zn
    have f0 : f.coeff 0=0 := by
      have hz := (mul_eq_zero.mp (show f.eval 0 * A 0=0 by linarith)).resolve_right ha
      rwa [Polynomial.coeff_zero_eq_eval_zero]
    obtain ⟨F,hF⟩ := Polynomial.X_dvd_iff.mpr f0
    have hn' : F≠0 := by intro h; apply hnF; simp [hF,h]
    have hless : F.natDegree<n := by rw [←hn,hF,Polynomial.natDegree_X_mul hn']; omega
    apply hn'; apply IH F.natDegree hless F G
    · intro t ht
      have h := H' t ht
      simp only [hF,Polynomial.eval_mul,Polynomial.eval_X] at h
      have h0 : t*(|t| * F.eval t*A t+G.eval t*B t)=0 := by ring_nf at h ⊢; exact h
      exact (mul_eq_zero.mp h0).resolve_left ht
    · rfl
end SpecGFAudit.PolarSignedSeparation
