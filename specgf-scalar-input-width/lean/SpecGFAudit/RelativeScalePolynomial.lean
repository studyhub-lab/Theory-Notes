import SpecGFAudit.CompactScalarShears
namespace SpecGFAudit.CompactScalarShears
noncomputable section
variable {r : ℕ}

/-- Restrict a true multivariate polynomial to (t*a,b/t); clear only a monomial denominator. -/
theorem relative_polynomial (p : P r) (a b : V r) : ∃ (n : ℕ) (q : Polynomial ℝ),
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
end
end SpecGFAudit.CompactScalarShears
