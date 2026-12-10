import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.Algebra.MvPolynomial.PDeriv
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Order.Interval.Set.Infinite
import Mathlib.Data.Real.Sqrt
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/- Actual compact polar at scalar output and input, with arbitrary factor width. -/
noncomputable section
open scoped BigOperators
namespace SpecGFAudit.CompactScalarShears
variable {r : ℕ}
abbrev V (r : ℕ) := Fin r → ℝ
abbrev P (r : ℕ) := MvPolynomial (Fin r ⊕ Fin r) ℝ
def dot (a b : V r) : ℝ := ∑ i, a i*b i
def len (a : V r) : ℝ := Real.sqrt (dot a a)
def scale (t : ℝ) (a : V r) : V r := fun i => t*a i
def ev (p : P r) (a b : V r) := MvPolynomial.eval (Sum.elim a b) p
def pol (a : V r) : V r := fun i => a i / len a
def dA (p : P r) (i : Fin r) := MvPolynomial.pderiv (.inl i) p
def dB (p : P r) (i : Fin r) := MvPolynomial.pderiv (.inr i) p
def upper (p : P r) : P r := ∑ i, MvPolynomial.X (.inr i) * dA p i
def lower (p : P r) : P r := ∑ i, MvPolynomial.X (.inl i) * dB p i

theorem ev_upper (p : P r) (a b : V r) :
    ev (upper p) a b = ∑ i, b i * ev (dA p i) a b := by simp [ev, upper]
theorem ev_lower (p : P r) (a b : V r) :
    ev (lower p) a b = ∑ i, a i * ev (dB p i) a b := by simp [ev, lower]
theorem dot_scale (t : ℝ) (a b : V r) : dot (scale t a) b = t * dot a b := by
  simp only [dot, scale, Finset.mul_sum, mul_assoc]
theorem len_scale (t : ℝ) (a : V r) : len (scale t a) = |t| * len a := by
  have h : dot (scale t a) (scale t a) = t^2 * dot a a := by
    simp only [dot, scale, Finset.mul_sum]
    apply Finset.sum_congr rfl; intro i _; ring
  rw [len,h,Real.sqrt_mul (sq_nonneg t),Real.sqrt_sq_eq_abs,len]

/-- The gradients of one-half (a·b-y)^2 are (a·b-y)b and (a·b-y)a, not independent
inputs. For nonzero row/column gradients their compact polar is precisely normalization. -/
def tangent (y : ℝ) (p : P r) (a b : V r) : ℝ :=
  (∑ i, pol (scale (dot a b-y) b) i * ev (dA p i) a b) +
  (∑ i, pol (scale (dot a b-y) a) i * ev (dB p i) a b)
def RegularAt (y : ℝ) (a b : V r) : Prop := len a ≠ 0 ∧ len b ≠ 0 ∧ dot a b ≠ y
def IsIntegral (y : ℝ) (p : P r) : Prop :=
  ∀ a b : V r, RegularAt y a b → tangent y p a b = 0

theorem tangent_eq (y : ℝ) (p : P r) (a b : V r) :
    tangent y p a b =
    ((dot a b-y) / (|dot a b-y| * len b))*ev (upper p) a b +
    ((dot a b-y) / (|dot a b-y| * len a))*ev (lower p) a b := by
  rw [ev_upper,ev_lower]
  simp only [tangent, pol, len_scale, scale, Finset.mul_sum]
  congr 1 <;> apply Finset.sum_congr rfl <;> intro i _ <;> ring

theorem tangent_zero_iff (y : ℝ) (p : P r) (a b : V r) (h : RegularAt y a b) :
    tangent y p a b = 0 ↔ len a * ev (upper p) a b + len b * ev (lower p) a b = 0 := by
  obtain ⟨ha,hb,hy⟩ := h
  have he : dot a b-y ≠ 0 := sub_ne_zero.mpr hy
  have hh : |dot a b-y| ≠ 0 := abs_ne_zero.mpr he
  let c := (dot a b-y)/(|dot a b-y| * len a * len b)
  have hc : c ≠ 0 := div_ne_zero he (mul_ne_zero (mul_ne_zero hh ha) hb)
  have hf : tangent y p a b = c*(len a*ev (upper p) a b + len b*ev (lower p) a b) := by
    rw [tangent_eq]; dsimp [c]; field_simp [ha,hb,hh]
  rw [hf,mul_eq_zero]; simp [hc]

private def line (f : P r) (g : (Fin r ⊕ Fin r) → Polynomial ℝ) : Polynomial ℝ :=
  MvPolynomial.eval₂Hom Polynomial.C g f

private theorem line_eval (f : P r) (g : (Fin r ⊕ Fin r) → Polynomial ℝ) (t : ℝ) :
    (line f g).eval t = MvPolynomial.eval (fun i => (g i).eval t) f := by
  change Polynomial.evalRingHom t (MvPolynomial.eval₂Hom Polynomial.C g f) = _
  rw [MvPolynomial.map_eval₂Hom]
  have hc : (Polynomial.evalRingHom t).comp Polynomial.C = RingHom.id ℝ := by
    ext x; simp
  rw [hc]; rfl

private theorem positive_identity {f : Polynomial ℝ} (h : ∀ t : ℝ, 0<t → f.eval t=0) : f=0 := by
  apply f.eq_zero_of_infinite_isRoot
  exact (Set.Ioi_infinite (0:ℝ)).mono (by intro x hx; exact h x hx)
private theorem negative_identity {f : Polynomial ℝ} (h : ∀ t : ℝ, t<0 → f.eval t=0) : f=0 := by
  apply f.eq_zero_of_infinite_isRoot
  exact (Set.Iio_infinite (0:ℝ)).mono (by intro x hx; exact h x hx)

/-- The signed dilation continuation factors the fixed target, so no continuum of targets is assumed. -/
theorem regular_separated {y : ℝ} {p : P r} (hp : IsIntegral y p) (a b : V r) (h : RegularAt y a b) :
    ev (upper p) a b=0 ∧ ev (lower p) a b=0 := by
  let g : (Fin r ⊕ Fin r) → Polynomial ℝ := Sum.elim (fun i => Polynomial.X*Polynomial.C (a i)) (fun i => Polynomial.C (b i))
  let u := line (upper p) g
  let v := line (lower p) g
  have huv (f : P r) (t : ℝ) : (line f g).eval t=ev f (scale t a) b := by
    rw [line_eval]; unfold ev
    apply congrArg (fun z => MvPolynomial.eval z f)
    funext i; cases i <;> simp [g,scale] <;> ring
  let k := Polynomial.X * Polynomial.C (dot a b) - Polynomial.C y
  let U := Polynomial.X*Polynomial.C (len a)*u
  let Vv := Polynomial.C (len b)*v
  have H (t : ℝ) (ht : t ≠ 0) :
      (t*dot a b-y) * (|t| * len a * u.eval t + len b * v.eval t)=0 := by
    by_cases hc : t*dot a b=y
    · rw [hc,sub_self,zero_mul]
    · have reg : RegularAt y (scale t a) b :=
        ⟨by rw [len_scale]; exact mul_ne_zero (abs_ne_zero.mpr ht) h.1, h.2.1, by rwa [dot_scale]⟩
      have Ht := (tangent_zero_iff y p _ _ reg).mp (hp _ _ reg)
      rw [len_scale, ←huv (upper p), ←huv (lower p)] at Ht
      exact mul_eq_zero_of_right _ Ht
  have hpos : k*(U+Vv)=0 := by
    apply positive_identity; intro t ht
    have ht' := H t ht.ne'; rw [abs_of_pos ht] at ht'
    simpa [k,U,Vv,mul_comm t] using ht'
  have hneg : k*(-U+Vv)=0 := by
    apply negative_identity; intro t ht
    have ht' := H t ht.ne; rw [abs_of_neg ht] at ht'
    simpa [k,U,Vv,mul_comm t] using ht'
  have hk : k ≠ 0 := by
    intro hh; have z := congrArg (Polynomial.eval (1:ℝ)) hh
    simp [k] at z
    exact h.2.2 (sub_eq_zero.mp z)
  have hp' := (mul_eq_zero.mp hpos).resolve_left hk
  have hm' := (mul_eq_zero.mp hneg).resolve_left hk
  have H1 := congrArg (Polynomial.eval (1:ℝ)) hp'
  have H2 := congrArg (Polynomial.eval (1:ℝ)) hm'
  have ha : scale 1 a = a := by funext i; simp [scale]
  simp [U,Vv,u,v,huv,ha] at H1 H2
  constructor
  · exact (mul_eq_zero.mp (show len a * ev (upper p) a b = 0 by linarith)).resolve_left h.1
  · exact (mul_eq_zero.mp (show len b * ev (lower p) a b = 0 by linarith)).resolve_left h.2.1


private theorem regular_on_box (hr : 0 < r) (y : ℝ) (a b : V r)
    (ha : ∀ i, |y| + 1 < a i) (hb : ∀ i, |y|+1 < b i) : RegularAt y a b := by
  let j : Fin r := ⟨0,hr⟩
  have h1a (i) : 1 < a i := lt_of_le_of_lt (by linarith [abs_nonneg y]) (ha i)
  have h1b (i) : 1 < b i := lt_of_le_of_lt (by linarith [abs_nonneg y]) (hb i)
  have hp (c d : V r) (hc : ∀ i, 1 < c i) (hd : ∀ i, 1 < d i) : c j ≤ dot c d := by
    have hj : c j ≤ c j * d j := by nlinarith [hc j, hd j, mul_nonneg (show 0 ≤ c j by linarith [hc j]) (show 0 ≤ d j - 1 by linarith [hd j])]
    exact hj.trans (Finset.single_le_sum (f := fun i => c i * d i)
      (fun i _ => mul_nonneg (by linarith [hc i]) (by linarith [hd i])) (Finset.mem_univ j))
  refine ⟨(Real.sqrt_pos.mpr (lt_of_lt_of_le (by linarith [h1a j]) (hp a a h1a h1a))).ne',
    (Real.sqrt_pos.mpr (lt_of_lt_of_le (by linarith [h1b j]) (hp b b h1b h1b))).ne', ?_⟩
  exact (lt_of_lt_of_le (show y < a j by linarith [le_abs_self y,ha j]) (hp a b h1a h1b)).ne'

private theorem zero_of_regular (hr : 0 < r) (f : P r) (y : ℝ)
    (h : ∀ a b, RegularAt y a b → ev f a b = 0) : f = 0 := by
  apply MvPolynomial.funext_set (fun _ => Set.Ioi (|y|+1)) (fun _ => Set.Ioi_infinite _)
  intro x hx
  let a : V r := fun i => x (.inl i)
  let b : V r := fun i => x (.inr i)
  have hx' : Sum.elim a b = x := by funext i; cases i <;> rfl
  have hr' := regular_on_box hr y a b (fun i => hx (.inl i) trivial) (fun i => hx (.inr i) trivial)
  have z := h a b hr'
  simpa [ev,hx'] using z

/-- Exact equality of polynomials, not just a condition on observed regular states. -/
theorem compact_integral_iff_shear_generators (hr : 0 < r) (y : ℝ) (p : P r) :
    IsIntegral y p ↔ upper p = 0 ∧ lower p = 0 := by
  constructor
  · intro h
    exact ⟨zero_of_regular hr _ y (fun a b reg => (regular_separated h a b reg).1),
           zero_of_regular hr _ y (fun a b reg => (regular_separated h a b reg).2)⟩
  · rintro ⟨h1,h2⟩ a b reg
    rw [tangent_eq,h1,h2]
    simp [ev]

/-- Changing the fixed target does not change the polynomial first-integral algebra. -/
theorem fixed_target_independent (hr : 0 < r) (y z : ℝ) (p : P r) :
    IsIntegral y p ↔ IsIntegral z p :=
  (compact_integral_iff_shear_generators hr y p).trans (compact_integral_iff_shear_generators hr z p).symm

end SpecGFAudit.CompactScalarShears
