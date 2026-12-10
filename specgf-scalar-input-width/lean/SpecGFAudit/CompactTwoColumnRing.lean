import SpecGFAudit.CompactFiniteShears
import Mathlib.Tactic.FinCases

/- The compact scalar m=n=1, r=2 invariant ring for the actual fixed target. -/
noncomputable section
namespace SpecGFAudit.CompactScalarShears
def minor (a b : V 2) : ℝ := a 0*b 1-a 1*b 0
def detSymbol : P 2 := MvPolynomial.X (.inl 0) * MvPolynomial.X (.inr 1) -
  MvPolynomial.X (.inl 1) * MvPolynomial.X (.inr 0)
def inMinor (q : Polynomial ℝ) : P 2 := q.eval₂ MvPolynomial.C detSymbol
theorem ev_detSymbol (a b : V 2) : ev detSymbol a b = minor a b := by simp [ev,detSymbol,minor]
theorem ev_inMinor (q : Polynomial ℝ) (a b : V 2) : ev (inMinor q) a b=q.eval (minor a b) := by
  unfold ev inMinor
  rw [Polynomial.hom_eval₂]
  have hc : (MvPolynomial.eval (Sum.elim a b)).comp MvPolynomial.C=RingHom.id ℝ := by ext x; simp
  rw [hc,Polynomial.eval₂_id]
  exact congrArg (fun x => q.eval x) (ev_detSymbol a b)

private def ca (t : ℝ) : V 2 := fun i => if i=0 then 0 else -t
private def cb : V 2 := fun i => if i=0 then 1 else 0
def restrictMinor (p : P 2) : Polynomial ℝ :=
  MvPolynomial.eval₂Hom Polynomial.C (Sum.elim
    (fun i => if i=0 then 0 else -Polynomial.X) (fun i => if i=0 then 1 else 0)) p

private theorem restriction_eval (p : P 2) (t : ℝ) :
    (restrictMinor p).eval t=ev p (ca t) cb := by
  unfold restrictMinor
  change Polynomial.evalRingHom t (MvPolynomial.eval₂Hom Polynomial.C _ p)=_
  rw [MvPolynomial.map_eval₂Hom]
  have hc : (Polynomial.evalRingHom t).comp Polynomial.C=RingHom.id ℝ := by ext x; simp
  rw [hc]
  change MvPolynomial.eval _ p = MvPolynomial.eval _ p
  apply congrArg (fun z => MvPolynomial.eval z p)
  funext i
  cases i with
  | inl j => fin_cases j <;> simp [ca]
  | inr j => fin_cases j <;> simp [cb]

private theorem canonical_elimination {p : P 2} {y : ℝ} (h : IsIntegral y p)
    (a b : V 2) (ha : a 0 ≠ 0) (hd : minor a b ≠ 0) :
    ev p a b = (restrictMinor p).eval (minor a b) := by
  let b' := slide b a ((1-b 0)/a 0)
  let a' := slide a b' (-(a 0))
  let b'' := slide b' a' (b' 1/minor a b)
  have b0 : b' 0=1 := by dsimp [b', slide]; field_simp [ha]; ring
  have a0 : a' 0=0 := by change a 0 + -a 0 * b' 0=0; rw [b0]; ring
  have a1 : a' 1= -minor a b := by dsimp [a',b',slide,minor]; field_simp [ha]; ring
  have ac : a'= ca (minor a b) := by
    funext i; fin_cases i
    · exact a0
    · simpa [ca] using a1
  have bc : b''=cb := by
    funext i; fin_cases i
    · change b' 0+b' 1/minor a b*a' 0=1
      rw [b0,a0]; ring
    · change b' 1+b' 1/minor a b*a' 1=0
      rw [a1]; field_simp [hd]; ring
  have A := integral_finite_shears (r:=2) (by decide) h a b ((1-b 0)/a 0)
  have B := integral_finite_shears (r:=2) (by decide) h a b' (-(a 0))
  have C := integral_finite_shears (r:=2) (by decide) h a' b' (b' 1/minor a b)
  calc
    ev p a b = ev p a b' := A.2.symm
    _ = ev p a' b' := B.1.symm
    _ = ev p a' b'' := C.2.symm
    _ = ev p (ca (minor a b)) cb := by rw [ac,bc]
    _ = (restrictMinor p).eval (minor a b) := (restriction_eval ..).symm

private theorem extEv {p q : P 2} (h : ∀ a b, ev p a b=ev q a b) : p=q := by
  apply MvPolynomial.funext; intro x
  let a : V 2 := fun i => x (.inl i)
  let b : V 2 := fun i => x (.inr i)
  have H : Sum.elim a b=x := by funext i; cases i <;> rfl
  simpa only [ev,H] using h a b

/-- Algebraic cancellation extends Gaussian elimination across the singular matrices. -/
theorem exact_two_column_form {p : P 2} {y : ℝ} (hp : IsIntegral y p) :
    p=inMinor (restrictMinor p) := by
  let guard : P 2 := MvPolynomial.X (.inl 0) * detSymbol
  have hg (a b : V 2) : ev guard a b=a 0 * minor a b := by simp [guard,ev,detSymbol,minor]
  have hn : guard≠0 := by
    intro H
    let a : V 2 := fun i => if i=0 then 1 else 0
    let b : V 2 := fun i => if i=0 then 0 else 1
    have E := hg a b
    rw [H] at E
    norm_num [ev,minor,a,b] at E
  have hz : guard * (p-inMinor (restrictMinor p))=0 := by
    apply extEv
    intro a b
    simp only [ev,map_mul,map_sub,map_zero]
    change ev guard a b * (ev p a b - ev (inMinor (restrictMinor p)) a b)=0
    rw [hg,ev_inMinor]
    by_cases h0 : a 0 =0
    · simp [h0]
    by_cases hd : minor a b=0
    · simp [hd]
    rw [canonical_elimination hp a b h0 hd,sub_self,mul_zero]
  exact sub_eq_zero.mp ((mul_eq_zero.mp hz).resolve_left hn)

/-- All determinant polynomials work; there are no other polynomial invariants. -/
theorem two_latent_integral_iff_det (y : ℝ) (p : P 2) :
    IsIntegral y p ↔ ∃ q : Polynomial ℝ, p=inMinor q := by
  refine ⟨fun h => ⟨restrictMinor p,exact_two_column_form h⟩,?_⟩
  rintro ⟨q,rfl⟩
  apply (finite_shears_iff_integral (r:=2) (by decide) _ _).mp
  intro a b t
  simp only [ev_inMinor]
  constructor <;> apply congrArg (fun x => q.eval x) <;> unfold minor slide <;> ring
end SpecGFAudit.CompactScalarShears
