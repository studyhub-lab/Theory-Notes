import SpecGFAudit.PolarSignedSeparation
import SpecGFAudit.RelativeScalePolynomial
import SpecGFAudit.CompactAllWidthsSL2
import SpecGFAudit.CompactTwoColumnRing
noncomputable section
open scoped BigOperators
namespace SpecGFAudit.CompactScalarShears
variable {r : ℕ}

private theorem dot_biscale (t s : ℝ) (a b : V r) :
    dot (scale t a) (scale s b) = (t*s)*dot a b := by
  simp only [dot,scale,Finset.mul_sum]
  apply Finset.sum_congr rfl; intro i _; ring

private theorem dot_nonneg (a : V r) : 0≤dot a a :=
  Finset.sum_nonneg fun i _ => mul_self_nonneg (a i)

def regPol (β : ℝ) (g : V r) : V r := fun i => g i / Real.sqrt (β+dot g g)
def regTangent (β y : ℝ) (p : P r) (a b : V r) : ℝ :=
  (∑ i,regPol β (scale (dot a b-y) b) i * ev (dA p i) a b)+
  (∑ i,regPol β (scale (dot a b-y) a) i * ev (dB p i) a b)
def IsRegIntegral (β y : ℝ) (p : P r) : Prop :=
  ∀ a b, RegularAt y a b → regTangent β y p a b=0

private def sh (β e : ℝ) (a : V r) := Real.sqrt (β+e^2*dot a a)
private theorem sh_pos {β : ℝ} (hβ : 0<β) (e : ℝ) (a : V r) : 0<sh β e a :=
  Real.sqrt_pos.mpr (add_pos_of_pos_of_nonneg hβ (mul_nonneg (sq_nonneg e) (dot_nonneg a)))

theorem regTangent_eq (β y : ℝ) (p : P r) (a b : V r) :
  regTangent β y p a b =
    (dot a b-y)/sh β (dot a b-y) b * ev (upper p) a b+
    (dot a b-y)/sh β (dot a b-y) a * ev (lower p) a b := by
  rw [ev_upper,ev_lower]
  simp only [regTangent,regPol,dot_biscale,sh,pow_two,scale,Finset.mul_sum]
  congr 1 <;> apply Finset.sum_congr rfl <;> intro i _ <;> ring

private theorem reg_zero_iff {β y : ℝ} (hβ : 0<β) (p : P r) (a b : V r) (he : dot a b-y≠0) :
    regTangent β y p a b=0 ↔ ev (upper p) a b * sh β (dot a b-y) a +
      ev (lower p) a b * sh β (dot a b-y) b = 0 := by
  have ha := (sh_pos hβ (dot a b-y) a).ne'; have hb := (sh_pos hβ (dot a b-y) b).ne'
  let c := (dot a b-y)/(sh β (dot a b-y) a*sh β (dot a b-y) b)
  have hc : c≠0 := div_ne_zero he (mul_ne_zero ha hb)
  have eqn : regTangent β y p a b = c*(ev (upper p) a b * sh β (dot a b-y) a +
      ev (lower p) a b * sh β (dot a b-y) b) := by
    rw [regTangent_eq]; dsimp [c]; field_simp [ha,hb] <;> ring
  rw [eqn,mul_eq_zero]; simp [hc]

private theorem rescale_sh (β e t : ℝ) (ht : t≠0) (b : V r) :
    |t| * sh β e (scale t⁻¹ b) = Real.sqrt (β*t^2+e^2*dot b b) := by
  unfold sh; rw [dot_biscale,←Real.sqrt_sq_eq_abs t,←Real.sqrt_mul (sq_nonneg t)]
  congr 1; field_simp [ht] <;> ring

private theorem reg_separates {β y : ℝ} (hβ : 0<β) {p : P r} (hp : IsRegIntegral β y p)
    (a b : V r) (reg : RegularAt y a b) :
    ev (upper p) a b=0 ∧ ev (lower p) a b=0 := by
  let e:=dot a b-y
  have he : e≠0 := sub_ne_zero.mpr reg.2.2
  let A : ℝ → ℝ := fun t => Real.sqrt (β+e^2*(t*t*dot a a))
  let B : ℝ → ℝ := fun t => Real.sqrt (β*t^2+e^2*dot b b)
  have ha0 : A 0≠0 := by simp [A,Real.sqrt_ne_zero'.mpr hβ]
  have bpos : 0<dot b b := by
    apply lt_of_le_of_ne (dot_nonneg b); intro h; apply reg.2.1; simp [len,←h]
  have hb0 : B 0≠0 := by simpa [B] using (Real.sqrt_pos.mpr (mul_pos (sq_pos_of_ne_zero he) bpos)).ne'
  have hcontA : Continuous A := Real.continuous_sqrt.comp (by fun_prop)
  have hcontB : Continuous B := Real.continuous_sqrt.comp (by fun_prop)
  have horbit (t : ℝ) (ht : t≠0) :
      |t| * ev (upper p) (scale t a) (scale t⁻¹ b)* A t+
      ev (lower p) (scale t a) (scale t⁻¹ b)*B t=0 := by
    have keep : dot (scale t a) (scale t⁻¹ b)=dot a b := by rw [dot_biscale]; simp [ht]
    have reg' : RegularAt y (scale t a) (scale t⁻¹ b) :=
      ⟨by rw [len_scale]; exact mul_ne_zero (abs_ne_zero.mpr ht) reg.1,
       by rw [len_scale]; exact mul_ne_zero (abs_ne_zero.mpr (inv_ne_zero ht)) reg.2.1,by rw [keep]; exact reg.2.2⟩
    have z := (reg_zero_iff hβ p _ _ (by rw [keep]; exact he)).mp (hp _ _ reg')
    rw [keep] at z
    have ha : A t=sh β e (scale t a) := by simp only [A,sh,dot_biscale]
    have hb : B t=|t| * sh β e (scale t⁻¹ b) := (rescale_sh β e t ht b).symm
    rw [ha,hb]
    calc
      _ = |t| * (ev (upper p) (scale t a) (scale t⁻¹ b)*sh β e (scale t a)+
        ev (lower p) (scale t a) (scale t⁻¹ b)*sh β e (scale t⁻¹ b)) := by ring
      _=0 := by rw [show ev (upper p) (scale t a) (scale t⁻¹ b)*sh β e (scale t a)+
        ev (lower p) (scale t a) (scale t⁻¹ b)*sh β e (scale t⁻¹ b)=0 from z,mul_zero]
  obtain ⟨n,u,hu⟩ := relative_polynomial (upper p) a b
  obtain ⟨m,v,hv⟩ := relative_polynomial (lower p) a b
  let f := Polynomial.X^m*u
  let g := Polynomial.X^n*v
  have H (t : ℝ) (ht : t≠0) : |t| * f.eval t * A t+g.eval t*B t=0 := by
    simp only [f,g,Polynomial.eval_mul,Polynomial.eval_pow,Polynomial.eval_X,hu t ht,hv t ht]
    calc
      _ = t^m*t^n*(|t| * ev (upper p) (scale t a) (scale t⁻¹ b)*A t+
        ev (lower p) (scale t a) (scale t⁻¹ b)*B t) := by ring
      _ = 0 := by rw [horbit _ ht,mul_zero]
  have hf := SpecGFAudit.PolarSignedSeparation.abs_polynomial_separation A B hcontA hcontB ha0 hb0 f g H
  have one (x : V r) : scale 1 x = x := by funext i; simp [scale]
  have hu0 := congrArg (Polynomial.eval (1:ℝ)) hf
  have hu' : ev (upper p) a b=0 := by simpa [f,hu 1 one_ne_zero,one] using hu0
  have hh := horbit 1 one_ne_zero
  have b1 : B 1≠0 := by
    dsimp [B]; apply (Real.sqrt_pos.mpr _).ne'; positivity
  simp [one,hu',b1] at hh
  exact ⟨hu',hh⟩

/-- The same invariant algebra for every β>0 at the true fixed target in every scalar factor width. -/
theorem reg_integral_iff_compact {β : ℝ} (hβ : 0<β) (hr : 0<r) (y : ℝ) (p : P r) :
    IsRegIntegral β y p ↔ IsIntegral y p := by
  constructor
  · intro h a b reg; rw [tangent_eq,(reg_separates hβ h a b reg).1,(reg_separates hβ h a b reg).2]; ring
  · intro h a b _; obtain ⟨u,v⟩ := (compact_integral_iff_shear_generators hr y p).mp h
    rw [regTangent_eq,u,v]; simp [ev]

theorem reg_integral_iff_SL2 {β : ℝ} (hβ : 0<β) (hr : 0<r) (y : ℝ) (p : P r) :
    IsRegIntegral β y p ↔ SL2Invariant p := (reg_integral_iff_compact hβ hr y p).trans (compact_integral_iff_SL2 hr y p)
theorem reg_two_column_iff_det {β : ℝ} (hβ : 0<β) (y : ℝ) (p : P 2) :
    IsRegIntegral β y p ↔ ∃ q : Polynomial ℝ, p=inMinor q :=
  (reg_integral_iff_compact hβ (by decide) y p).trans (two_latent_integral_iff_det y p)
end SpecGFAudit.CompactScalarShears
