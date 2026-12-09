import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import SymmetricModulusNorms.ModulusDefs

/-!
# Theorem 2: End-to-End Universal Breakdown of `‖|X|_{p,sym}‖_∞` for All `p ∈ [1, ∞) \ {2}`
-/

noncomputable section

namespace SymmetricModulusNorms

theorem log_four_lt_three_halves : Real.log 4 < 3 / 2 := by
  have h1 : (9 / 8 : ℝ) ≤ Real.exp (1 / 8 : ℝ) := by
    linarith [Real.add_one_le_exp (1 / 8 : ℝ)]
  have h12 : (9 / 8 : ℝ) ^ 12 ≤ (Real.exp (1 / 8 : ℝ)) ^ 12 :=
    pow_le_pow_left₀ (by norm_num) h1 12
  have hexp : (Real.exp (1 / 8 : ℝ)) ^ 12 = Real.exp (3 / 2 : ℝ) := by
    rw [← Real.exp_nat_mul]
    norm_num
  have h4 : (4 : ℝ) < Real.exp (3 / 2 : ℝ) := by
    have hnum : (4 : ℝ) < (9 / 8 : ℝ) ^ 12 := by norm_num
    linarith
  calc Real.log 4 < Real.log (Real.exp (3 / 2 : ℝ)) := Real.log_lt_log (by norm_num) h4
    _ = 3 / 2 := Real.log_exp (3 / 2 : ℝ)

def k2Pyth (p : ℝ) : ℝ := 16 * (10 * p ^ 2 - 27 * p + 4) / 15625
def k1Pyth (p : ℝ) : ℝ := (7225 * p ^ 3 - 13225 * p ^ 2 + 2976 * p - 512) / 62500
def k0Pyth (p : ℝ) : ℝ := 8 * (5 * p ^ 2 - 39 * p + 8) / 15625

def numPyth (p : ℝ) : ℝ :=
  let t := Real.exp (p * Real.log 4)
  k2Pyth p * t ^ 2 + k1Pyth p * t + k0Pyth p

def gppRegimeI (p : ℝ) : ℝ :=
  let lam0 := (4 * Real.exp (p * Real.log 4) + 1) / 5
  numPyth p / (p ^ 2 * Real.exp ((2 - 1 / p) * Real.log lam0))

theorem numPyth_at_two : numPyth 2 = 0 := by
  unfold numPyth k2Pyth k1Pyth k0Pyth
  have h4_2 : Real.exp (2 * Real.log 4) = 16 := by
    rw [show (2 : ℝ) * Real.log 4 = ((2 : ℕ) : ℝ) * Real.log 4 by norm_num,
      Real.exp_nat_mul, Real.exp_log (by norm_num : (0 : ℝ) < 4)]
    norm_num
  rw [h4_2]
  norm_num

theorem regime_I_pyth_numerator_neg {p : ℝ} (hp1 : 1 ≤ p) (hp2 : p < 2) :
    numPyth p < 0 := by
  by_cases hmid : p ≤ 3 / 2
  · unfold numPyth k2Pyth k1Pyth k0Pyth
    set t : ℝ := Real.exp (p * Real.log 4)
    have ht : 0 < t := Real.exp_pos _
    set u : ℝ := p - 1
    have hu0 : 0 ≤ u := by dsimp [u]; linarith
    have hu1 : u ≤ 1 / 2 := by dsimp [u]; linarith
    have hp_eq : p = 1 + u := by dsimp [u]; ring
    rw [hp_eq]
    have hc2 : 16 * (10 * (1 + u) ^ 2 - 27 * (1 + u) + 4) / 15625 < 0 := by nlinarith
    have hc1 : (7225 * (1 + u) ^ 3 - 13225 * (1 + u) ^ 2 + 2976 * (1 + u) - 512) / 62500 < 0 := by
      have hu3 : u ^ 3 ≤ (1 / 2 : ℝ) ^ 3 := pow_le_pow_left₀ hu0 hu1 3
      nlinarith
    have hc0 : 8 * (5 * (1 + u) ^ 2 - 39 * (1 + u) + 8) / 15625 < 0 := by nlinarith
    have ht2 : 0 < t ^ 2 := sq_pos_of_pos ht
    nlinarith [mul_neg_of_neg_of_pos hc2 ht2, mul_neg_of_neg_of_pos hc1 ht]
  · have hp_gt : 3 / 2 < p := lt_of_not_ge hmid
    set v : ℝ := 2 - p
    have hv_pos : 0 < v := by dsimp [v]; linarith
    have hv_lt : v < 1 / 2 := by dsimp [v]; linarith
    have hp_eq : p = 2 - v := by dsimp [v]; ring
    set t : ℝ := Real.exp (p * Real.log 4)
    set tLow : ℝ := 8 * (2 - 3 * v)
    have ht_gt : tLow < t := by
      have h4_2 : Real.exp (2 * Real.log 4) = 16 := by
        rw [show (2 : ℝ) * Real.log 4 = ((2 : ℕ) : ℝ) * Real.log 4 by norm_num,
          Real.exp_nat_mul, Real.exp_log (by norm_num : (0 : ℝ) < 4)]
        norm_num
      have hexp_split : t = 16 * Real.exp (-v * Real.log 4) := by
        dsimp [t]; rw [hp_eq, show (2 - v) * Real.log 4 = 2 * Real.log 4 + (-v * Real.log 4) by ring,
          Real.exp_add, h4_2]
      have harg_gt : -(3 / 2 : ℝ) * v < -v * Real.log 4 := by
        nlinarith [log_four_lt_three_halves, hv_pos]
      have hexp_gt : Real.exp (-(3 / 2 : ℝ) * v) < Real.exp (-v * Real.log 4) :=
        Real.exp_lt_exp.mpr harg_gt
      have hexp_ge_lin : 1 - (3 / 2 : ℝ) * v ≤ Real.exp (-(3 / 2 : ℝ) * v) := by
        linarith [Real.add_one_le_exp (-(3 / 2 : ℝ) * v)]
      rw [hexp_split]
      dsimp [tLow]
      linarith
    have hk2_neg : k2Pyth p < 0 := by
      unfold k2Pyth; rw [hp_eq]; nlinarith [hv_pos, hv_lt]
    have hslope_neg : k2Pyth p * (t + tLow) + k1Pyth p < 0 := by
      have h1m2v : 0 < 1 - 2 * v := by linarith
      have h2v : 0 < 2 * v := by linarith
      have hBern : -(2 * k2Pyth p * tLow + k1Pyth p) =
          (507 / 3125 : ℝ) * (1 - 2 * v) ^ 3 +
          (2338 / 3125 : ℝ) * (2 * v) * (1 - 2 * v) ^ 2 +
          (161859 / 250000 : ℝ) * (2 * v) ^ 2 * (1 - 2 * v) +
          (68703 / 500000 : ℝ) * (2 * v) ^ 3 := by
        unfold k2Pyth k1Pyth; dsimp [tLow]; rw [hp_eq]; ring
      have hPosBern : 0 < -(2 * k2Pyth p * tLow + k1Pyth p) := by
        rw [hBern]; positivity
      nlinarith [hk2_neg, ht_gt, hPosBern]
    have hdiff_neg : numPyth p < k2Pyth p * tLow ^ 2 + k1Pyth p * tLow + k0Pyth p := by
      unfold numPyth
      have hid : (k2Pyth p * t ^ 2 + k1Pyth p * t + k0Pyth p) -
          (k2Pyth p * tLow ^ 2 + k1Pyth p * tLow + k0Pyth p) =
          (t - tLow) * (k2Pyth p * (t + tLow) + k1Pyth p) := by dsimp [t]; ring
      nlinarith [ht_gt, hslope_neg, hid]
    set w : ℝ := 1 / 2 - v
    have hw_pos : 0 < w := by dsimp [w]; linarith
    have hv_w : v = 1 / 2 - w := by dsimp [w]; ring
    have htop_neg : k2Pyth p * tLow ^ 2 + k1Pyth p * tLow + k0Pyth p < 0 := by
      have hid2 : k2Pyth p * tLow ^ 2 + k1Pyth p * tLow + k0Pyth p =
          -(2 * v / 15625) *
            (42543 / 8 + (198069 / 4) * w + (249073 / 2) * w ^ 2 + 67755 * w ^ 3) := by
        unfold k2Pyth k1Pyth k0Pyth; dsimp [tLow]; rw [hp_eq, hv_w]; ring
      rw [hid2]
      have hpos_poly : 0 < 42543 / 8 + (198069 / 4) * w + (249073 / 2) * w ^ 2 + 67755 * w ^ 3 := by
        positivity
      have hv_div_neg : -(2 * v / 15625) < 0 := by linarith
      exact mul_neg_of_neg_of_pos hv_div_neg hpos_poly
    linarith

theorem regime_I_curvature_neg {p : ℝ} (hp1 : 1 ≤ p) (hp2 : p < 2) :
    gppRegimeI p < 0 := by
  unfold gppRegimeI
  have hnum := regime_I_pyth_numerator_neg hp1 hp2
  have hden : 0 < p ^ 2 * Real.exp ((2 - 1 / p) * Real.log ((4 * Real.exp (p * Real.log 4) + 1) / 5)) :=
    mul_pos (by positivity) (Real.exp_pos _)
  exact div_neg_of_neg_of_pos hnum hden

def gppRegimeII (p : ℝ) : ℝ :=
  -Real.exp (Real.log (4 / 5) / p) * (5 * (5 * p - 2) / (8 * p ^ 2))

theorem regime_II_curvature_neg {p : ℝ} (hp : 2 < p) :
    gppRegimeII p < 0 := by
  unfold gppRegimeII
  have hexp : 0 < Real.exp (Real.log (4 / 5) / p) := Real.exp_pos _
  have hfrac : 0 < 5 * (5 * p - 2) / (8 * p ^ 2) :=
    div_pos (by linarith) (by positivity)
  nlinarith

theorem strict_violation_of_neg_second_deriv {E : Type*} [AddCommGroup E] [Module ℝ E]
    (Φ : E → ℝ) (X₀ H : E) (hHom2 : Φ (X₀ + X₀) = 2 * Φ X₀)
    {g' : ℝ → ℝ} {δ L : ℝ} (hδ : 0 < δ) (hL : L < 0)
    (hg : ∀ t : ℝ, |t| < δ → HasDerivAt (fun s => Φ (X₀ + s • H)) (g' t) t)
    (hg'' : HasDerivAt g' L 0) :
    ∃ ε : ℝ, 0 < ε ∧ Φ (X₀ + ε • H) + Φ (X₀ - ε • H) < Φ ((X₀ + ε • H) + (X₀ - ε • H)) := by
  let g : ℝ → ℝ := fun s => Φ (X₀ + s • H)
  have hlim := hg''.tendsto_slope_zero
  rw [Metric.tendsto_nhdsWithin_nhds] at hlim
  rcases hlim (-L / 4) (by linarith) with ⟨η, hη, hslope⟩
  let ε : ℝ := min (δ / 2) (η / 2)
  have hε_pos : 0 < ε := lt_min (by linarith) (by linarith)
  have hε_lt_δ : ε < δ := lt_of_le_of_lt (min_le_left _ _) (by linarith)
  have hε_lt_η : ε < η := lt_of_le_of_lt (min_le_right _ _) (by linarith)
  let ψ : ℝ → ℝ := fun s => -(g s + g (-s) - 2 * g 0 - (L / 4) * s ^ 2)
  let ψ' : ℝ → ℝ := fun s => -(g' s - g' (-s) - (L / 2) * s)
  have hψ_deriv : ∀ s ∈ Set.Icc 0 ε, HasDerivAt ψ (ψ' s) s := by
    intro s hs
    have hs_abs : |s| < δ := by rw [abs_of_nonneg hs.1]; linarith [hs.2]
    have hns_abs : |-s| < δ := by rwa [abs_neg]
    have hd1 : HasDerivAt g (g' s) s := hg s hs_abs
    have hd2 : HasDerivAt (fun u => g (-u)) (-g' (-s)) s := by
      simpa using (hg (-s) hns_abs).comp s (hasDerivAt_id s).neg
    have hd_sq : HasDerivAt (fun u : ℝ => (L / 4) * u ^ 2) ((L / 2) * s) s := by
      convert ((hasDerivAt_pow 2 s).const_mul (L / 4)) using 1; ring
    have hd_comb := ((hd1.add hd2).sub (hasDerivAt_const s (2 * g 0))).sub hd_sq
    convert hd_comb.neg using 1; ring
  have hψ_cont : ContinuousOn ψ (Set.Icc 0 ε) :=
    fun s hs => (hψ_deriv s hs).continuousAt.continuousWithinAt
  have hψ_diff : DifferentiableOn ℝ ψ (interior (Set.Icc 0 ε)) :=
    fun s hs => (hψ_deriv s (interior_subset hs)).differentiableAt.differentiableWithinAt
  have hψ_nonneg : ∀ s ∈ interior (Set.Icc 0 ε), 0 ≤ deriv ψ s := by
    intro s hs
    rw [interior_Icc] at hs
    rw [(hψ_deriv s ⟨le_of_lt hs.1, le_of_lt hs.2⟩).deriv]
    have hs_ne : s ∈ ({0} : Set ℝ)ᶜ := by simp [ne_of_gt hs.1]
    have hns_ne : -s ∈ ({0} : Set ℝ)ᶜ := by simp [ne_of_lt (neg_lt_zero.mpr hs.1)]
    have hs_dist : dist s 0 < η := by rw [Real.dist_eq, sub_zero, abs_of_pos hs.1]; linarith [hs.2]
    have hns_dist : dist (-s) 0 < η := by rw [Real.dist_eq, sub_zero, abs_neg, abs_of_pos hs.1]; linarith [hs.2]
    have hb1 := hslope hs_ne hs_dist
    have hb2 := hslope hns_ne hns_dist
    rw [Real.dist_eq, zero_add, smul_eq_mul] at hb1 hb2
    have h_pos_s : (s⁻¹ * (g' s - g' 0)) - L < -L / 4 := (abs_lt.mp hb1).2
    have h_neg_s : ((-s)⁻¹ * (g' (-s) - g' 0)) - L < -L / 4 := (abs_lt.mp hb2).2
    have hmul1 : g' s - g' 0 < (3 * L / 4) * s := by
      have hm := mul_lt_mul_of_pos_left (show s⁻¹ * (g' s - g' 0) < 3 * L / 4 by linarith) hs.1
      have hcan : s * (s⁻¹ * (g' s - g' 0)) = g' s - g' 0 := by field_simp [ne_of_gt hs.1]
      linarith
    have hmul2 : -(3 * L / 4) * s < g' (-s) - g' 0 := by
      have hm := mul_lt_mul_of_pos_left (show (-s)⁻¹ * (g' (-s) - g' 0) < 3 * L / 4 by linarith) hs.1
      have hcan : s * ((-s)⁻¹ * (g' (-s) - g' 0)) = -(g' (-s) - g' 0) := by
        have hsne : s ≠ 0 := ne_of_gt hs.1
        field_simp [hsne]
      linarith
    dsimp [ψ']
    nlinarith [hs.1, hL]
  have hmono := monotoneOn_of_deriv_nonneg (convex_Icc 0 ε) hψ_cont hψ_diff hψ_nonneg
  have h0_le_ε : ψ 0 ≤ ψ ε := hmono ⟨le_rfl, le_of_lt hε_pos⟩ ⟨le_of_lt hε_pos, le_rfl⟩ (le_of_lt hε_pos)
  have hψ0 : ψ 0 = 0 := by dsimp [ψ]; rw [neg_zero]; ring
  rw [hψ0] at h0_le_ε
  dsimp [ψ, g] at h0_le_ε
  have hsum_eq : (X₀ + ε • H) + (X₀ - ε • H) = X₀ + X₀ := by module
  have hneg_term : (L / 4) * ε ^ 2 < 0 := by
    have hε2 : 0 < ε ^ 2 := sq_pos_of_pos hε_pos
    nlinarith
  have hg0 : Φ (X₀ + (0 : ℝ) • H) = Φ X₀ := by simp
  have hg_neg : Φ (X₀ + (-ε) • H) = Φ (X₀ - ε • H) := congrArg Φ (by module)
  refine ⟨ε, hε_pos, ?_⟩
  rw [hsum_eq, hHom2]
  rw [hg0, hg_neg] at h0_le_ε
  linarith

def HasQuadJet (f : ℝ → ℝ) (a₀ a₁ a₂ : ℝ) : Prop :=
  f 0 = a₀ ∧
  Filter.Tendsto (fun ε : ℝ => (f ε - (a₀ + a₁ * ε + a₂ * ε ^ 2)) / ε ^ 2)
    (nhdsWithin 0 ({0}ᶜ)) (nhds 0)

lemma HasQuadJet.congr_params {f g : ℝ → ℝ} {a₀ a₁ a₂ b₀ b₁ b₂ : ℝ}
    (hf : HasQuadJet f a₀ a₁ a₂) (hfg : f = g) (h0 : a₀ = b₀) (h1 : a₁ = b₁) (h2 : a₂ = b₂) :
    HasQuadJet g b₀ b₁ b₂ := by
  subst hfg; subst h0; subst h1; subst h2; exact hf

lemma hasQuadJet_congr_nhds {f g : ℝ → ℝ} {a₀ a₁ a₂ δ : ℝ}
    (hf : HasQuadJet f a₀ a₁ a₂) (hδ : 0 < δ) (hfg : ∀ ε : ℝ, |ε| < δ → g ε = f ε) :
    HasQuadJet g a₀ a₁ a₂ := by
  refine ⟨by rw [hfg 0 (by simpa using hδ), hf.1], ?_⟩
  refine hf.2.congr' ?_
  rw [Filter.EventuallyEq, eventually_nhdsWithin_iff, Metric.eventually_nhds_iff]
  refine ⟨δ, hδ, fun ε hε _ => ?_⟩
  rw [Real.dist_eq, sub_zero] at hε
  rw [hfg ε hε]

lemma hasQuadJet_poly (a₀ a₁ a₂ : ℝ) :
    HasQuadJet (fun ε : ℝ => a₀ + a₁ * ε + a₂ * ε ^ 2) a₀ a₁ a₂ := by
  refine ⟨by ring, ?_⟩
  have hfn : (fun ε : ℝ => ((a₀ + a₁ * ε + a₂ * ε ^ 2) - (a₀ + a₁ * ε + a₂ * ε ^ 2)) / ε ^ 2) =
      fun _ => (0 : ℝ) := by
    funext ε; simp
  rw [hfn]
  exact tendsto_const_nhds

lemma hasQuadJet_poly_quartic (a₀ a₁ a₂ a₃ a₄ : ℝ) :
    HasQuadJet (fun ε : ℝ => a₀ + a₁ * ε + a₂ * ε ^ 2 + a₃ * ε ^ 3 + a₄ * ε ^ 4) a₀ a₁ a₂ := by
  refine ⟨by ring, ?_⟩
  have hcont : Continuous (fun ε : ℝ => a₃ * ε + a₄ * ε ^ 2) := by continuity
  have hlim : Filter.Tendsto (fun ε : ℝ => a₃ * ε + a₄ * ε ^ 2) (nhdsWithin 0 ({0}ᶜ)) (nhds 0) := by
    have h1 := (hcont.continuousAt (x := 0)).tendsto.mono_left (nhdsWithin_le_nhds (s := ({0} : Set ℝ)ᶜ))
    rw [show a₃ * (0 : ℝ) + a₄ * (0 : ℝ) ^ 2 = 0 by ring] at h1
    exact h1
  refine hlim.congr' ?_
  rw [Filter.EventuallyEq, eventually_nhdsWithin_iff]
  refine Filter.Eventually.of_forall fun ε hε => ?_
  have hne : ε ≠ 0 := by simpa using hε
  field_simp [hne]; ring

lemma HasQuadJet.tendsto_zero {f : ℝ → ℝ} {a₀ a₁ a₂ : ℝ} (hf : HasQuadJet f a₀ a₁ a₂) :
    Filter.Tendsto f (nhdsWithin 0 ({0}ᶜ)) (nhds a₀) := by
  have hsq : Filter.Tendsto (fun ε : ℝ => ε ^ 2) (nhdsWithin 0 ({0}ᶜ)) (nhds 0) := by
    have hc : Continuous (fun ε : ℝ => ε ^ 2) := by continuity
    have h1 := (hc.continuousAt (x := 0)).tendsto.mono_left (nhdsWithin_le_nhds (s := ({0} : Set ℝ)ᶜ))
    rw [show (0 : ℝ) ^ 2 = 0 by ring] at h1
    exact h1
  have hp : Filter.Tendsto (fun ε : ℝ => a₀ + a₁ * ε + a₂ * ε ^ 2) (nhdsWithin 0 ({0}ᶜ)) (nhds a₀) := by
    have hc : Continuous (fun ε : ℝ => a₀ + a₁ * ε + a₂ * ε ^ 2) := by continuity
    have h1 := (hc.continuousAt (x := 0)).tendsto.mono_left (nhdsWithin_le_nhds (s := ({0} : Set ℝ)ᶜ))
    rw [show a₀ + a₁ * (0 : ℝ) + a₂ * (0 : ℝ) ^ 2 = a₀ by ring] at h1
    exact h1
  have hcomb := (hf.2.mul hsq).add hp
  rw [zero_mul, zero_add] at hcomb
  refine hcomb.congr' ?_
  rw [Filter.EventuallyEq, eventually_nhdsWithin_iff]
  refine Filter.Eventually.of_forall fun ε hε => ?_
  have hne : ε ≠ 0 := by simpa using hε
  field_simp [hne]; ring

lemma HasQuadJet.slope_tendsto {f : ℝ → ℝ} {a₀ a₁ a₂ : ℝ} (hf : HasQuadJet f a₀ a₁ a₂) :
    Filter.Tendsto (fun ε : ℝ => (f ε - a₀) / ε) (nhdsWithin 0 ({0}ᶜ)) (nhds a₁) := by
  have hid : Filter.Tendsto (fun ε : ℝ => ε) (nhdsWithin 0 ({0}ᶜ)) (nhds 0) :=
    (continuous_id.continuousAt (x := 0)).tendsto.mono_left (nhdsWithin_le_nhds (s := ({0} : Set ℝ)ᶜ))
  have hlin : Filter.Tendsto (fun ε : ℝ => a₁ + a₂ * ε) (nhdsWithin 0 ({0}ᶜ)) (nhds a₁) := by
    have hc : Continuous (fun ε : ℝ => a₁ + a₂ * ε) := by continuity
    have h1 := (hc.continuousAt (x := 0)).tendsto.mono_left (nhdsWithin_le_nhds (s := ({0} : Set ℝ)ᶜ))
    rw [show a₁ + a₂ * (0 : ℝ) = a₁ by ring] at h1
    exact h1
  have hcomb := (hf.2.mul hid).add hlin
  rw [zero_mul, zero_add] at hcomb
  refine hcomb.congr' ?_
  rw [Filter.EventuallyEq, eventually_nhdsWithin_iff]
  refine Filter.Eventually.of_forall fun ε hε => ?_
  have hne : ε ≠ 0 := by simpa using hε
  field_simp [hne]; ring

lemma HasQuadJet.add {f g : ℝ → ℝ} {a₀ a₁ a₂ b₀ b₁ b₂ : ℝ}
    (hf : HasQuadJet f a₀ a₁ a₂) (hg : HasQuadJet g b₀ b₁ b₂) :
    HasQuadJet (fun ε => f ε + g ε) (a₀ + b₀) (a₁ + b₁) (a₂ + b₂) := by
  refine ⟨by simp [hf.1, hg.1], ?_⟩
  have hsum := hf.2.add hg.2
  rw [add_zero] at hsum
  refine hsum.congr' ?_
  rw [Filter.EventuallyEq, eventually_nhdsWithin_iff]
  refine Filter.Eventually.of_forall fun ε hε => ?_
  have hne : ε ≠ 0 := by simpa using hε
  field_simp [hne]; ring

lemma HasQuadJet.sub {f g : ℝ → ℝ} {a₀ a₁ a₂ b₀ b₁ b₂ : ℝ}
    (hf : HasQuadJet f a₀ a₁ a₂) (hg : HasQuadJet g b₀ b₁ b₂) :
    HasQuadJet (fun ε => f ε - g ε) (a₀ - b₀) (a₁ - b₁) (a₂ - b₂) := by
  refine ⟨by simp [hf.1, hg.1], ?_⟩
  have hsub := hf.2.sub hg.2
  rw [sub_self] at hsub
  refine hsub.congr' ?_
  rw [Filter.EventuallyEq, eventually_nhdsWithin_iff]
  refine Filter.Eventually.of_forall fun ε hε => ?_
  have hne : ε ≠ 0 := by simpa using hε
  field_simp [hne]; ring

lemma HasQuadJet.const_mul {f : ℝ → ℝ} {a₀ a₁ a₂ : ℝ} (c : ℝ) (hf : HasQuadJet f a₀ a₁ a₂) :
    HasQuadJet (fun ε => c * f ε) (c * a₀) (c * a₁) (c * a₂) := by
  refine ⟨by simp [hf.1], ?_⟩
  have hm := hf.2.const_mul c
  rw [mul_zero] at hm
  refine hm.congr' ?_
  rw [Filter.EventuallyEq, eventually_nhdsWithin_iff]
  refine Filter.Eventually.of_forall fun ε hε => ?_
  have hne : ε ≠ 0 := by simpa using hε
  field_simp [hne]

lemma HasQuadJet.mul {f g : ℝ → ℝ} {a₀ a₁ a₂ b₀ b₁ b₂ : ℝ}
    (hf : HasQuadJet f a₀ a₁ a₂) (hg : HasQuadJet g b₀ b₁ b₂) :
    HasQuadJet (fun ε => f ε * g ε)
      (a₀ * b₀) (a₀ * b₁ + a₁ * b₀) (a₀ * b₂ + a₁ * b₁ + a₂ * b₀) := by
  refine ⟨by simp [hf.1, hg.1], ?_⟩
  have hp : Filter.Tendsto (fun ε : ℝ => a₀ + a₁ * ε + a₂ * ε ^ 2) (nhdsWithin 0 ({0}ᶜ)) (nhds a₀) := by
    have hc : Continuous (fun ε : ℝ => a₀ + a₁ * ε + a₂ * ε ^ 2) := by continuity
    have h1 := (hc.continuousAt (x := 0)).tendsto.mono_left (nhdsWithin_le_nhds (s := ({0} : Set ℝ)ᶜ))
    rw [show a₀ + a₁ * (0 : ℝ) + a₂ * (0 : ℝ) ^ 2 = a₀ by ring] at h1
    exact h1
  have htail : Filter.Tendsto (fun ε : ℝ => ε * (a₁ * b₂ + a₂ * b₁ + a₂ * b₂ * ε))
      (nhdsWithin 0 ({0}ᶜ)) (nhds 0) := by
    have hc : Continuous (fun ε : ℝ => ε * (a₁ * b₂ + a₂ * b₁ + a₂ * b₂ * ε)) := by continuity
    have h1 := (hc.continuousAt (x := 0)).tendsto.mono_left (nhdsWithin_le_nhds (s := ({0} : Set ℝ)ᶜ))
    rw [show (0 : ℝ) * (a₁ * b₂ + a₂ * b₁ + a₂ * b₂ * (0 : ℝ)) = 0 by ring] at h1
    exact h1
  have hcomb := ((hf.2.mul hg.tendsto_zero).add (hp.mul hg.2)).add htail
  simp only [zero_mul, mul_zero, add_zero] at hcomb
  refine hcomb.congr' ?_
  rw [Filter.EventuallyEq, eventually_nhdsWithin_iff]
  refine Filter.Eventually.of_forall fun ε hε => ?_
  have hne : ε ≠ 0 := by simpa using hε
  field_simp [hne]; ring

lemma HasQuadJet.inv {g : ℝ → ℝ} {b₀ b₁ b₂ : ℝ} (hg : HasQuadJet g b₀ b₁ b₂) (hb₀ : b₀ ≠ 0) :
    HasQuadJet (fun ε => (g ε)⁻¹)
      (b₀⁻¹) (-(b₁ / b₀ ^ 2)) ((b₁ ^ 2 - b₀ * b₂) / b₀ ^ 3) := by
  set c₀ := b₀⁻¹
  set c₁ := -(b₁ / b₀ ^ 2)
  set c₂ := (b₁ ^ 2 - b₀ * b₂) / b₀ ^ 3
  refine ⟨by simp [hg.1, c₀], ?_⟩
  have hginv : Filter.Tendsto (fun ε => (g ε)⁻¹) (nhdsWithin 0 ({0}ᶜ)) (nhds c₀) :=
    hg.tendsto_zero.inv₀ hb₀
  have hqc : Filter.Tendsto (fun ε : ℝ => c₀ + c₁ * ε + c₂ * ε ^ 2) (nhdsWithin 0 ({0}ᶜ)) (nhds c₀) := by
    have hc : Continuous (fun ε : ℝ => c₀ + c₁ * ε + c₂ * ε ^ 2) := by continuity
    have h1 := (hc.continuousAt (x := 0)).tendsto.mono_left (nhdsWithin_le_nhds (s := ({0} : Set ℝ)ᶜ))
    rw [show c₀ + c₁ * (0 : ℝ) + c₂ * (0 : ℝ) ^ 2 = c₀ by ring] at h1
    exact h1
  have htail : Filter.Tendsto
      (fun ε : ℝ => ε * (b₁ * c₂ + b₂ * c₁ + b₂ * c₂ * ε))
      (nhdsWithin 0 ({0}ᶜ)) (nhds 0) := by
    have hc : Continuous (fun ε : ℝ => ε * (b₁ * c₂ + b₂ * c₁ + b₂ * c₂ * ε)) := by continuity
    have h1 := (hc.continuousAt (x := 0)).tendsto.mono_left (nhdsWithin_le_nhds (s := ({0} : Set ℝ)ᶜ))
    rw [show (0 : ℝ) * (b₁ * c₂ + b₂ * c₁ + b₂ * c₂ * (0 : ℝ)) = 0 by ring] at h1
    exact h1
  have hcomb := (hginv.neg).mul ((hg.2.mul hqc).add htail)
  simp only [zero_mul, add_zero, mul_zero] at hcomb
  have hg_ev_ne : ∀ᶠ ε in nhdsWithin 0 ({0}ᶜ), g ε ≠ 0 :=
    hg.tendsto_zero.eventually_ne hb₀
  refine hcomb.congr' ?_
  filter_upwards [hg_ev_ne, self_mem_nhdsWithin] with ε hge hε
  have hne : ε ≠ 0 := by simpa using hε
  dsimp only [c₀, c₁, c₂]
  field_simp [hne, hge, hb₀]
  ring

def remRpow (r u : ℝ) : ℝ :=
  if u = 0 then 0 else ((1 + u) ^ r - (1 + r * u + (r * (r - 1) / 2) * u ^ 2)) / u ^ 2

lemma remRpow_spec (r u : ℝ) :
    (1 + u) ^ r = 1 + r * u + (r * (r - 1) / 2) * u ^ 2 + remRpow r u * u ^ 2 := by
  unfold remRpow
  by_cases hu : u = 0
  · subst hu; simp
  · rw [if_neg hu]; field_simp [hu]; ring

lemma tendsto_remRpow_zero (r : ℝ) :
    Filter.Tendsto (remRpow r) (nhds 0) (nhds 0) := by
  rw [Metric.tendsto_nhds_nhds]
  intro ε hε
  let φ' : ℝ → ℝ := fun s => r * (1 + s) ^ (r - 1)
  have hderiv1 : ∀ s : ℝ, |s| < 1 / 2 → HasDerivAt (fun x : ℝ => (1 + x) ^ r) (φ' s) s := by
    intro s hs
    have h1s : 0 < 1 + s := by linarith [(abs_lt.mp hs).1]
    have hd := (Real.hasDerivAt_rpow_const (p := r) (x := 1 + s) (Or.inl (ne_of_gt h1s))).comp
      s ((hasDerivAt_id s).const_add 1)
    convert hd using 1; dsimp [φ']; ring
  have hderiv2 : HasDerivAt φ' (r * (r - 1)) 0 := by
    dsimp [φ']
    have hd := ((Real.hasDerivAt_rpow_const (p := r - 1) (x := 1 + (0 : ℝ)) (Or.inl (by norm_num))).comp
      (0 : ℝ) ((hasDerivAt_id (0 : ℝ)).const_add 1)).const_mul r
    convert hd using 1; simp
  have hlim := hderiv2.tendsto_slope_zero
  rw [Metric.tendsto_nhdsWithin_nhds] at hlim
  rcases hlim ε hε with ⟨δ₀, hδ₀, hslope⟩
  let δ : ℝ := min (1 / 2) δ₀
  have hδ : 0 < δ := lt_min (by norm_num) hδ₀
  refine ⟨δ, hδ, fun u hu => ?_⟩
  rw [Real.dist_eq, sub_zero] at hu ⊢
  by_cases hu0 : u = 0
  · subst hu0; simp [remRpow, hε]
  · unfold remRpow
    rw [if_neg hu0]
    have hu_half : |u| < 1 / 2 := lt_of_lt_of_le hu (min_le_left _ _)
    have hu_δ₀ : |u| < δ₀ := lt_of_lt_of_le hu (min_le_right _ _)
    let σ : ℝ := if 0 < u then 1 else -1
    have hσ_sq : σ ^ 2 = 1 := by dsimp [σ]; split_ifs <;> norm_num
    have hσ_abs : σ * |u| = u := by
      dsimp [σ]
      split_ifs with hpos
      · rw [abs_of_pos hpos, one_mul]
      · have hneg : u < 0 := lt_of_le_of_ne (not_lt.mp hpos) hu0
        rw [abs_of_neg hneg]; ring
    let a : ℝ := |u|
    have ha_pos : 0 < a := abs_pos.mpr hu0
    let rem_fn : ℝ → ℝ := fun t =>
      (1 + σ * t) ^ r - (1 + r * (σ * t) + (r * (r - 1) / 2) * (σ * t) ^ 2)
    let rem_d : ℝ → ℝ := fun t =>
      σ * (φ' (σ * t) - φ' 0 - (r * (r - 1)) * (σ * t))
    have hrem_deriv : ∀ t ∈ Set.Icc 0 a, HasDerivAt rem_fn (rem_d t) t := by
      intro t ht
      have hst_abs : |σ * t| < 1 / 2 := by
        rw [abs_mul, show |σ| = 1 by (dsimp [σ]; split_ifs <;> norm_num), one_mul, abs_of_nonneg ht.1]
        exact lt_of_le_of_lt ht.2 hu_half
      have hd_main := (hderiv1 (σ * t) hst_abs).comp t ((hasDerivAt_id t).const_mul σ)
      have hd_lin := ((hasDerivAt_id t).const_mul σ).const_mul r
      have hd_quad := (((hasDerivAt_id t).const_mul σ).pow 2).const_mul (r * (r - 1) / 2)
      have hphi0 : φ' 0 = r := by dsimp [φ']; simp
      convert (hd_main.sub ((hasDerivAt_const t (1 : ℝ)).add hd_lin |>.add hd_quad)) using 1
      dsimp [rem_d]; rw [hphi0]; ring
    have habs_sigma : |σ| = 1 := by dsimp [σ]; split_ifs <;> norm_num
    have hrem_d_bound : ∀ t ∈ interior (Set.Icc 0 a), |rem_d t| ≤ ε * t := by
      intro t ht
      rw [interior_Icc] at ht
      have hst_ne : σ * t ∈ ({0} : Set ℝ)ᶜ := by
        simp only [Set.mem_compl_iff, Set.mem_singleton_iff]
        intro h0
        have : σ ^ 2 * t = 0 := by linear_combination σ * h0
        rw [hσ_sq, one_mul] at this
        exact (ne_of_gt ht.1) this
      have hst_dist : dist (σ * t) 0 < δ₀ := by
        rw [Real.dist_eq, sub_zero, abs_mul, habs_sigma, one_mul, abs_of_pos ht.1]
        exact lt_of_lt_of_le ht.2 (le_of_lt hu_δ₀)
      have hb := hslope hst_ne hst_dist
      rw [Real.dist_eq, zero_add, smul_eq_mul] at hb
      have hsne : σ * t ≠ 0 := by simpa using hst_ne
      have hcan : (σ * t) * ((σ * t)⁻¹ * (φ' (σ * t) - φ' 0) - r * (r - 1)) =
          φ' (σ * t) - φ' 0 - r * (r - 1) * (σ * t) := by
        rw [mul_sub, mul_inv_cancel_left₀ hsne]; ring
      have hId : |rem_d t| = t * |(σ * t)⁻¹ * (φ' (σ * t) - φ' 0) - r * (r - 1)| := by
        dsimp [rem_d]
        rw [abs_mul, habs_sigma, one_mul, ← hcan, abs_mul, abs_mul, habs_sigma, one_mul,
          abs_of_pos ht.1]
      have hmul := mul_lt_mul_of_pos_left hb ht.1
      rw [← hId] at hmul
      linarith
    let B_up : ℝ → ℝ := fun t => (ε / 2) * t ^ 2 - rem_fn t
    let B_dn : ℝ → ℝ := fun t => (ε / 2) * t ^ 2 + rem_fn t
    have hup_deriv : ∀ t ∈ Set.Icc 0 a, HasDerivAt B_up (ε * t - rem_d t) t := by
      intro t ht
      have hd_sq : HasDerivAt (fun x : ℝ => (ε / 2) * x ^ 2) (ε * t) t := by
        convert ((hasDerivAt_pow 2 t).const_mul (ε / 2)) using 1; ring
      exact hd_sq.sub (hrem_deriv t ht)
    have hdn_deriv : ∀ t ∈ Set.Icc 0 a, HasDerivAt B_dn (ε * t + rem_d t) t := by
      intro t ht
      have hd_sq : HasDerivAt (fun x : ℝ => (ε / 2) * x ^ 2) (ε * t) t := by
        convert ((hasDerivAt_pow 2 t).const_mul (ε / 2)) using 1; ring
      exact hd_sq.add (hrem_deriv t ht)
    have hup_mono := monotoneOn_of_deriv_nonneg (convex_Icc 0 a)
      (fun t ht => (hup_deriv t ht).continuousAt.continuousWithinAt)
      (fun t ht => (hup_deriv t (interior_subset ht)).differentiableAt.differentiableWithinAt)
      (fun t ht => by
        rw [(hup_deriv t (interior_subset ht)).deriv]
        linarith [(abs_le.mp (hrem_d_bound t ht)).2])
    have hdn_mono := monotoneOn_of_deriv_nonneg (convex_Icc 0 a)
      (fun t ht => (hdn_deriv t ht).continuousAt.continuousWithinAt)
      (fun t ht => (hdn_deriv t (interior_subset ht)).differentiableAt.differentiableWithinAt)
      (fun t ht => by
        rw [(hdn_deriv t (interior_subset ht)).deriv]
        linarith [(abs_le.mp (hrem_d_bound t ht)).1])
    have h1 := hup_mono ⟨le_rfl, le_of_lt ha_pos⟩ ⟨le_of_lt ha_pos, le_rfl⟩ (le_of_lt ha_pos)
    have h2 := hdn_mono ⟨le_rfl, le_of_lt ha_pos⟩ ⟨le_of_lt ha_pos, le_rfl⟩ (le_of_lt ha_pos)
    have hrem0 : rem_fn 0 = 0 := by dsimp [rem_fn]; simp
    dsimp [B_up, B_dn] at h1 h2
    rw [hrem0] at h1 h2
    have hrem_a : rem_fn a = (1 + u) ^ r - (1 + r * u + (r * (r - 1) / 2) * u ^ 2) := by
      dsimp [rem_fn, a]; rw [hσ_abs]
    have ha_sq : a ^ 2 = u ^ 2 := by dsimp [a]; exact sq_abs u
    rw [hrem_a, ha_sq] at h1 h2
    have hu2_pos : 0 < u ^ 2 := sq_pos_of_ne_zero hu0
    have habs_num : |(1 + u) ^ r - (1 + r * u + (r * (r - 1) / 2) * u ^ 2)| ≤ (ε / 2) * u ^ 2 :=
      abs_le.mpr ⟨by linarith, by linarith⟩
    rw [abs_div, abs_of_pos hu2_pos]
    have hdiv : |(1 + u) ^ r - (1 + r * u + (r * (r - 1) / 2) * u ^ 2)| / u ^ 2 ≤ ε / 2 := by
      rw [div_le_iff₀ hu2_pos]; exact habs_num
    linarith

lemma HasQuadJet.rpow_pos {f : ℝ → ℝ} {c₀ c₁ c₂ : ℝ} (r : ℝ)
    (hf : HasQuadJet f c₀ c₁ c₂) (hc₀ : 0 < c₀) :
    HasQuadJet (fun ε => (f ε) ^ r)
      (c₀ ^ r)
      (r * c₀ ^ (r - 1) * c₁)
      (r * c₀ ^ (r - 1) * c₂ + (r * (r - 1) / 2) * c₀ ^ (r - 2) * c₁ ^ 2) := by
  have hc₀_ne : c₀ ≠ 0 := ne_of_gt hc₀
  have hc₀_nn : 0 ≤ c₀ := le_of_lt hc₀
  refine ⟨by simp [hf.1], ?_⟩
  let u : ℝ → ℝ := fun ε => (f ε - c₀) / c₀
  have hu_jet : HasQuadJet u 0 (c₁ / c₀) (c₂ / c₀) := by
    refine ⟨by dsimp [u]; rw [hf.1, sub_self, zero_div], ?_⟩
    have hm := hf.2.const_mul c₀⁻¹
    rw [mul_zero] at hm
    refine hm.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with ε hε
    have hne : ε ≠ 0 := by simpa using hε
    dsimp [u]
    field_simp [hne, hc₀_ne]
    ring
  have hu_zero : Filter.Tendsto u (nhdsWithin 0 ({0}ᶜ)) (nhds 0) := hu_jet.tendsto_zero
  have hu_slope : Filter.Tendsto (fun ε => u ε / ε) (nhdsWithin 0 ({0}ᶜ)) (nhds (c₁ / c₀)) := by
    simpa using hu_jet.slope_tendsto
  have hrem_lim : Filter.Tendsto (fun ε => remRpow r (u ε)) (nhdsWithin 0 ({0}ᶜ)) (nhds 0) :=
    (tendsto_remRpow_zero r).comp hu_zero
  have hu_sq_jet : HasQuadJet (fun ε => (u ε) ^ 2) 0 0 ((c₁ / c₀) ^ 2) :=
    (hu_jet.mul hu_jet).congr_params (by funext ε; ring) (by ring) (by ring) (by ring)
  have hinner := ((hu_jet.2.const_mul r).add (hu_sq_jet.2.const_mul (r * (r - 1) / 2))).add
    (hrem_lim.mul (hu_slope.pow 2))
  simp only [mul_zero, add_zero, zero_mul] at hinner
  have hscaled := hinner.const_mul (c₀ ^ r)
  rw [mul_zero] at hscaled
  have hf_pos : ∀ᶠ ε in nhdsWithin 0 ({0}ᶜ), 0 < f ε :=
    hf.tendsto_zero.eventually (lt_mem_nhds hc₀)
  refine hscaled.congr' ?_
  filter_upwards [hf_pos, self_mem_nhdsWithin] with ε hfe hε
  have hne : ε ≠ 0 := by simpa using hε
  have hf_split : (f ε) ^ r = c₀ ^ r * (1 + u ε) ^ r := by
    have heq : f ε = c₀ * (1 + u ε) := by dsimp [u]; field_simp [hc₀_ne]; ring
    have h1u_nn : 0 ≤ 1 + u ε := by
      have : 0 < c₀ * (1 + u ε) := by rwa [← heq]
      nlinarith [hc₀]
    rw [heq, Real.mul_rpow hc₀_nn h1u_nn]
  have hc_r1 : c₀ ^ r * c₀⁻¹ = c₀ ^ (r - 1) := by
    rw [← Real.rpow_neg_one c₀, ← Real.rpow_add hc₀]; ring_nf
  have hc_r2 : c₀ ^ r * (c₀⁻¹) ^ 2 = c₀ ^ (r - 2) := by
    have hsq : (c₀⁻¹) ^ 2 = c₀ ^ (-2 : ℝ) := by
      rw [show (-2 : ℝ) = -(2 : ℝ) by norm_num, Real.rpow_neg hc₀_nn, Real.rpow_two, inv_pow]
    rw [hsq, ← Real.rpow_add hc₀]; ring_nf
  have hlin_term : c₀ ^ r * (r * (c₁ / c₀)) = r * c₀ ^ (r - 1) * c₁ := by
    calc c₀ ^ r * (r * (c₁ / c₀)) = r * (c₀ ^ r * c₀⁻¹) * c₁ := by ring
      _ = r * c₀ ^ (r - 1) * c₁ := by rw [hc_r1]
  have hquad_term : c₀ ^ r * (r * (c₂ / c₀) + (r * (r - 1) / 2) * (c₁ / c₀) ^ 2) =
      r * c₀ ^ (r - 1) * c₂ + (r * (r - 1) / 2) * c₀ ^ (r - 2) * c₁ ^ 2 := by
    calc c₀ ^ r * (r * (c₂ / c₀) + (r * (r - 1) / 2) * (c₁ / c₀) ^ 2)
        = r * (c₀ ^ r * c₀⁻¹) * c₂ + (r * (r - 1) / 2) * (c₀ ^ r * (c₀⁻¹) ^ 2) * c₁ ^ 2 := by ring
      _ = r * c₀ ^ (r - 1) * c₂ + (r * (r - 1) / 2) * c₀ ^ (r - 2) * c₁ ^ 2 := by rw [hc_r1, hc_r2]
  rw [hf_split, remRpow_spec r (u ε), ← hlin_term, ← hquad_term]
  dsimp only [u]
  field_simp [hne, hc₀_ne]
  ring

lemma HasQuadJet.sqrt {f : ℝ → ℝ} {c₀ c₁ c₂ : ℝ}
    (hf : HasQuadJet f c₀ c₁ c₂) (hc₀ : 0 < c₀) :
    HasQuadJet (fun ε => Real.sqrt (f ε))
      (Real.sqrt c₀)
      (c₁ / (2 * Real.sqrt c₀))
      (c₂ / (2 * Real.sqrt c₀) - c₁ ^ 2 / (8 * (Real.sqrt c₀) ^ 3)) := by
  have hrp := hf.rpow_pos (1 / 2 : ℝ) hc₀
  have hs0 : Real.sqrt c₀ = c₀ ^ (1 / 2 : ℝ) := Real.sqrt_eq_rpow c₀
  have hs_pos : 0 < Real.sqrt c₀ := Real.sqrt_pos.mpr hc₀
  have hs_ne : Real.sqrt c₀ ≠ 0 := ne_of_gt hs_pos
  have hs_sq : (Real.sqrt c₀) ^ 2 = c₀ := Real.sq_sqrt (le_of_lt hc₀)
  have hm1 : c₀ ^ ((1 / 2 : ℝ) - 1) = (Real.sqrt c₀)⁻¹ := by
    rw [show (1 / 2 : ℝ) - 1 = -(1 / 2 : ℝ) by norm_num, Real.rpow_neg (le_of_lt hc₀), ← hs0]
  have hm2 : c₀ ^ ((1 / 2 : ℝ) - 2) = ((Real.sqrt c₀) ^ 3)⁻¹ := by
    have h3 : c₀ ^ (3 / 2 : ℝ) = (Real.sqrt c₀) ^ 3 := by
      calc c₀ ^ (3 / 2 : ℝ) = c₀ ^ ((1 : ℝ) + 1 / 2) := by norm_num
        _ = c₀ ^ (1 : ℝ) * c₀ ^ (1 / 2 : ℝ) := Real.rpow_add hc₀ 1 (1 / 2)
        _ = (Real.sqrt c₀) ^ 2 * Real.sqrt c₀ := by rw [Real.rpow_one, ← hs0, hs_sq]
        _ = (Real.sqrt c₀) ^ 3 := by ring
    rw [show (1 / 2 : ℝ) - 2 = -(3 / 2 : ℝ) by norm_num, Real.rpow_neg (le_of_lt hc₀), h3]
  refine hrp.congr_params (by funext ε; exact (Real.sqrt_eq_rpow (f ε)).symm) hs0.symm ?_ ?_
  · rw [hm1]; field_simp [hs_ne]
  · rw [hm1, hm2]; field_simp [hs_ne]; ring

lemma hasQuadJet_zero_of_abs_le_rpow {f : ℝ → ℝ} {C δ p : ℝ}
    (hf0 : f 0 = 0) (hC : 0 ≤ C) (hδ : 0 < δ) (hp : 2 < p)
    (hbnd : ∀ ε : ℝ, |ε| < δ → |f ε| ≤ C * |ε| ^ p) :
    HasQuadJet f 0 0 0 := by
  refine ⟨hf0, ?_⟩
  rw [Metric.tendsto_nhdsWithin_nhds]
  intro η hη
  have hp2 : 0 < p - 2 := by linarith
  let base : ℝ := min (δ / 2) ((η / (C + 1)) ^ (1 / (p - 2)))
  have hbase_pos : 0 < base := by
    refine lt_min (by linarith) ?_
    exact Real.rpow_pos_of_pos (div_pos hη (by linarith)) _
  refine ⟨base, hbase_pos, fun ε hε_ne hε_dist => ?_⟩
  rw [Real.dist_eq, sub_zero] at hε_dist ⊢
  have hne : ε ≠ 0 := by simpa using hε_ne
  have habs_pos : 0 < |ε| := abs_pos.mpr hne
  have hlt_δ : |ε| < δ := lt_of_lt_of_le hε_dist (le_trans (min_le_left _ _) (by linarith))
  have hlt_pow : |ε| < (η / (C + 1)) ^ (1 / (p - 2)) :=
    lt_of_lt_of_le hε_dist (min_le_right _ _)
  have hpow_lt : |ε| ^ (p - 2) < η / (C + 1) := by
    calc |ε| ^ (p - 2)
        < ((η / (C + 1)) ^ (1 / (p - 2))) ^ (p - 2) :=
          Real.rpow_lt_rpow (le_of_lt habs_pos) hlt_pow hp2
      _ = (η / (C + 1)) ^ ((1 / (p - 2)) * (p - 2)) :=
          (Real.rpow_mul (le_of_lt (div_pos hη (by linarith))) _ _).symm
      _ = η / (C + 1) := by rw [div_mul_cancel₀ (1 : ℝ) (ne_of_gt hp2), Real.rpow_one]
  simp only [zero_mul, add_zero, sub_zero]
  rw [abs_div, abs_of_pos (sq_pos_of_ne_zero hne)]
  have hdiv_le : |f ε| / |ε| ^ 2 ≤ C * |ε| ^ (p - 2) := by
    rw [div_le_iff₀ (sq_pos_of_pos habs_pos)]
    calc |f ε| ≤ C * |ε| ^ p := hbnd ε hlt_δ
      _ = C * (|ε| ^ (p - 2) * |ε| ^ (2 : ℝ)) := by
          rw [← Real.rpow_add habs_pos]; ring_nf
      _ = C * |ε| ^ (p - 2) * |ε| ^ 2 := by rw [Real.rpow_two]; ring
  calc |f ε| / ε ^ 2 = |f ε| / |ε| ^ 2 := by rw [sq_abs]
    _ ≤ C * |ε| ^ (p - 2) := hdiv_le
    _ ≤ (C + 1) * |ε| ^ (p - 2) := by
        nlinarith [Real.rpow_pos_of_pos habs_pos (p - 2)]
    _ < (C + 1) * (η / (C + 1)) := mul_lt_mul_of_pos_left hpow_lt (by linarith)
    _ = η := mul_div_cancel₀ η (by linarith)

theorem exists_midpoint_violation_of_hasQuadJet_neg {E : Type*} [AddCommGroup E] [Module ℝ E]
    (Φ : E → ℝ) (X₀ H : E) (hHom2 : Φ (X₀ + X₀) = 2 * Φ X₀)
    {a₀ a₁ a₂ : ℝ} (hJet : HasQuadJet (fun ε : ℝ => Φ (X₀ + ε • H)) a₀ a₁ a₂)
    (ha₂ : a₂ < 0) :
    ∃ ε : ℝ, 0 < ε ∧ Φ (X₀ + ε • H) + Φ (X₀ - ε • H) < Φ ((X₀ + ε • H) + (X₀ - ε • H)) := by
  let g : ℝ → ℝ := fun ε => Φ (X₀ + ε • H)
  have hg0 : g 0 = a₀ := hJet.1
  have hlim := hJet.2
  rw [Metric.tendsto_nhdsWithin_nhds] at hlim
  rcases hlim (-a₂ / 2) (by linarith) with ⟨δ, hδ, hball⟩
  let ε : ℝ := δ / 2
  have hε_pos : 0 < ε := by dsimp [ε]; linarith
  have hpos_ne : ε ∈ ({0} : Set ℝ)ᶜ := by simp [ne_of_gt hε_pos]
  have hneg_ne : -ε ∈ ({0} : Set ℝ)ᶜ := by simp [ne_of_lt (neg_lt_zero.mpr hε_pos)]
  have hpos_d : dist ε 0 < δ := by rw [Real.dist_eq, sub_zero, abs_of_pos hε_pos]; dsimp [ε]; linarith
  have hneg_d : dist (-ε) 0 < δ := by rw [Real.dist_eq, sub_zero, abs_neg, abs_of_pos hε_pos]; dsimp [ε]; linarith
  have hb1_raw := hball hpos_ne hpos_d
  have hb2_raw := hball hneg_ne hneg_d
  rw [Real.dist_eq, sub_zero] at hb1_raw hb2_raw
  have hb1 : (g ε - (a₀ + a₁ * ε + a₂ * ε ^ 2)) / ε ^ 2 < -a₂ / 2 := (abs_lt.mp hb1_raw).2
  have hb2 : (g (-ε) - (a₀ + a₁ * (-ε) + a₂ * (-ε) ^ 2)) / (-ε) ^ 2 < -a₂ / 2 := (abs_lt.mp hb2_raw).2
  have hε2 : 0 < ε ^ 2 := sq_pos_of_pos hε_pos
  have hm1 := mul_lt_mul_of_pos_right hb1 hε2
  have hm2 := mul_lt_mul_of_pos_right hb2 hε2
  have hc1 : (g ε - (a₀ + a₁ * ε + a₂ * ε ^ 2)) / ε ^ 2 * ε ^ 2 =
      g ε - (a₀ + a₁ * ε + a₂ * ε ^ 2) := div_mul_cancel₀ _ (ne_of_gt hε2)
  have hc2 : (g (-ε) - (a₀ + a₁ * (-ε) + a₂ * (-ε) ^ 2)) / (-ε) ^ 2 * ε ^ 2 =
      g (-ε) - (a₀ - a₁ * ε + a₂ * ε ^ 2) := by
    rw [neg_sq]
    convert div_mul_cancel₀ (g (-ε) - (a₀ + a₁ * (-ε) + a₂ * ε ^ 2)) (ne_of_gt hε2) using 1
    ring
  rw [hc1] at hm1
  rw [hc2] at hm2
  have hsum_eq : (X₀ + ε • H) + (X₀ - ε • H) = X₀ + X₀ := by module
  have hg_neg : g (-ε) = Φ (X₀ - ε • H) := congrArg Φ (by module)
  have hg_zero : Φ X₀ = a₀ := by simpa [g] using hg0
  refine ⟨ε, hε_pos, ?_⟩
  rw [hsum_eq, hHom2, hg_zero, ← hg_neg]
  nlinarith [hm1, hm2, hε2, ha₂]

def matX0Pyth : Mat2 := mkMat2 3 2 (-2) 0
def matE22 : Mat2 := mkMat2 0 0 0 1
def matRegimeI (ε : ℝ) : Mat2 := matX0Pyth + ε • matE22

def mu1RegimeI (p ε : ℝ) : ℝ :=
  let R := Real.sqrt ((9 - ε ^ 2) ^ 2 + 4 * (6 - 2 * ε) ^ 2)
  let lam1 := (17 + ε ^ 2 + R) / 2
  let lam2 := (17 + ε ^ 2 - R) / 2
  ((13 - lam2) / R) * (lam1 ^ (p / 2)) + ((lam1 - 13) / R) * (lam2 ^ (p / 2))

theorem symModOpNorm2_regimeI_eq {p ε : ℝ} (hp : 1 ≤ p) (hε : |ε| < 1) :
    symModOpNorm2 p (matRegimeI ε) = (mu1RegimeI p ε) ^ (1 / p) := by
  have hε_lt := abs_lt.mp hε
  have hε2_lt : ε ^ 2 < 1 := by nlinarith [hε_lt.1, hε_lt.2]
  set P := (matRegimeI ε).transpose * matRegimeI ε
  set Q := matRegimeI ε * (matRegimeI ε).transpose
  have hP00 : P 0 0 = 13 := by
    simp [P, matRegimeI, matX0Pyth, matE22, mkMat2, Matrix.mul_apply, Matrix.transpose_apply,
      Fin.sum_univ_two]; norm_num
  have hP11 : P 1 1 = 4 + ε ^ 2 := by
    simp [P, matRegimeI, matX0Pyth, matE22, mkMat2, Matrix.mul_apply, Matrix.transpose_apply,
      Fin.sum_univ_two]; ring
  have hP01 : P 0 1 = 6 - 2 * ε := by
    simp [P, matRegimeI, matX0Pyth, matE22, mkMat2, Matrix.mul_apply, Matrix.transpose_apply,
      Fin.sum_univ_two]; ring
  have hQ00 : Q 0 0 = 13 := by
    simp [Q, matRegimeI, matX0Pyth, matE22, mkMat2, Matrix.mul_apply, Matrix.transpose_apply,
      Fin.sum_univ_two]; norm_num
  have hQ11 : Q 1 1 = 4 + ε ^ 2 := by
    simp [Q, matRegimeI, matX0Pyth, matE22, mkMat2, Matrix.mul_apply, Matrix.transpose_apply,
      Fin.sum_univ_two]; ring
  have hQ01 : Q 0 1 = -(6 - 2 * ε) := by
    simp [Q, matRegimeI, matX0Pyth, matE22, mkMat2, Matrix.mul_apply, Matrix.transpose_apply,
      Fin.sum_univ_two]; ring
  set D_val : ℝ := (9 - ε ^ 2) ^ 2 + 4 * (6 - 2 * ε) ^ 2
  have hDiscP : symDisc2 P = D_val := by
    unfold symDisc2; rw [hP00, hP11, hP01]; dsimp [D_val]; ring
  have hDiscQ : symDisc2 Q = D_val := by
    unfold symDisc2; rw [hQ00, hQ11, hQ01]; dsimp [D_val]; ring
  have hD_pos : 0 < D_val := by
    have : 8 < 9 - ε ^ 2 := by linarith
    dsimp [D_val]; nlinarith [sq_nonneg (6 - 2 * ε)]
  set R : ℝ := Real.sqrt D_val
  have hR_pos : 0 < R := Real.sqrt_pos.mpr hD_pos
  have hR_ne : R ≠ 0 := ne_of_gt hR_pos
  have hMaxP : symEigMax2 P = (17 + ε ^ 2 + R) / 2 := by
    unfold symEigMax2; rw [hP00, hP11, hDiscP]; dsimp [R]; ring
  have hMinP : symEigMin2 P = (17 + ε ^ 2 - R) / 2 := by
    unfold symEigMin2; rw [hP00, hP11, hDiscP]; dsimp [R]; ring
  have hMaxQ : symEigMax2 Q = (17 + ε ^ 2 + R) / 2 := by
    unfold symEigMax2; rw [hQ00, hQ11, hDiscQ]; dsimp [R]; ring
  have hMinQ : symEigMin2 Q = (17 + ε ^ 2 - R) / 2 := by
    unfold symEigMin2; rw [hQ00, hQ11, hDiscQ]; dsimp [R]; ring
  set lam1 : ℝ := (17 + ε ^ 2 + R) / 2
  set lam2 : ℝ := (17 + ε ^ 2 - R) / 2
  have hlam2_nn : 0 ≤ lam2 := by
    have h := (symEigMin2_gram_nonneg (matRegimeI ε)).1
    rwa [hMinP] at h
  have hlam2_le_lam1 : lam2 ≤ lam1 := by dsimp [lam1, lam2]; linarith
  have hlpow_le : lam2 ^ (p / 2) ≤ lam1 ^ (p / 2) :=
    Real.rpow_le_rpow hlam2_nn hlam2_le_lam1 (by linarith)
  have hP_pow : psdPow2 (p / 2) P =
      (((lam1 ^ (p / 2) - lam2 ^ (p / 2)) / R) • P) +
        (((lam1 * (lam2 ^ (p / 2)) - lam2 * (lam1 ^ (p / 2))) / R) • (1 : Mat2)) := by
    unfold psdPow2
    rw [hDiscP, hMaxP, hMinP]
    dsimp only
    rw [if_neg hR_ne]
  have hQ_pow : psdPow2 (p / 2) Q =
      (((lam1 ^ (p / 2) - lam2 ^ (p / 2)) / R) • Q) +
        (((lam1 * (lam2 ^ (p / 2)) - lam2 * (lam1 ^ (p / 2))) / R) • (1 : Mat2)) := by
    unfold psdPow2
    rw [hDiscQ, hMaxQ, hMinQ]
    dsimp only
    rw [if_neg hR_ne]
  set M := symModMeanPow2 p (matRegimeI ε)
  have hM_eq : M = (1 / 2 : ℝ) • (psdPow2 (p / 2) P + psdPow2 (p / 2) Q) := rfl
  have hM01 : M 0 1 = 0 := by
    rw [hM_eq, hP_pow, hQ_pow]
    simp only [Matrix.smul_apply, Matrix.add_apply, Matrix.one_apply,
      show ¬((0 : Fin 2) = 1) by decide, ↓reduceIte, smul_eq_mul, hP01, hQ01]
    ring
  have hM00 : M 0 0 = mu1RegimeI p ε := by
    rw [hM_eq, hP_pow, hQ_pow]
    unfold mu1RegimeI
    simp only [Matrix.smul_apply, Matrix.add_apply, Matrix.one_apply, ↓reduceIte, smul_eq_mul,
      hP00, hQ00]
    dsimp [R, D_val, lam1, lam2]
    field_simp [hR_ne]; ring
  have hMdiff : 0 ≤ M 0 0 - M 1 1 := by
    have hdiff_eq : M 0 0 - M 1 1 = ((lam1 ^ (p / 2) - lam2 ^ (p / 2)) / R) * (9 - ε ^ 2) := by
      rw [hM_eq, hP_pow, hQ_pow]
      simp only [Matrix.smul_apply, Matrix.add_apply, Matrix.one_apply, ↓reduceIte, smul_eq_mul,
        hP00, hQ00, hP11, hQ11]
      field_simp [hR_ne]; ring
    rw [hdiff_eq]
    exact mul_nonneg (div_nonneg (by linarith) (le_of_lt hR_pos)) (by linarith)
  have hEigM : symEigMax2 M = mu1RegimeI p ε := by
    unfold symEigMax2 symDisc2
    rw [hM01, show (M 0 0 - M 1 1) ^ 2 + 4 * (0 : ℝ) ^ 2 = (M 0 0 - M 1 1) ^ 2 by ring,
      Real.sqrt_sq hMdiff, hM00]
    ring
  unfold symModOpNorm2
  rw [hEigM]

theorem regime_I_matrix_counterexample {p : ℝ} (hp1 : 1 ≤ p) (hp2 : p < 2) :
    ∃ A B : Mat2, symModOpNorm2 p A + symModOpNorm2 p B < symModOpNorm2 p (A + B) := by
  have hp_pos : 0 < p := lt_of_lt_of_le (by norm_num) hp1
  have hp_ne : p ≠ 0 := ne_of_gt hp_pos
  let D_fn : ℝ → ℝ := fun ε => (9 - ε ^ 2) ^ 2 + 4 * (6 - 2 * ε) ^ 2
  have hD_jet : HasQuadJet D_fn 225 (-96) (-2) := by
    have heq : D_fn = fun ε => 225 + (-96) * ε + (-2) * ε ^ 2 + 0 * ε ^ 3 + 1 * ε ^ 4 := by
      funext ε; dsimp [D_fn]; ring
    rw [heq]; exact hasQuadJet_poly_quartic 225 (-96) (-2) 0 1
  let R_fn : ℝ → ℝ := fun ε => Real.sqrt (D_fn ε)
  have hR_jet : HasQuadJet R_fn 15 (-16 / 5) (-51 / 125) := by
    have hs := hD_jet.sqrt (by norm_num)
    have h225 : Real.sqrt 225 = 15 := by
      rw [show (225 : ℝ) = 15 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    rw [h225] at hs
    exact hs.congr_params rfl (by norm_num) (by norm_num) (by norm_num)
  have hRinv_jet : HasQuadJet (fun ε => (R_fn ε)⁻¹) (1 / 15) (16 / 1125) (409 / 84375) :=
    (hR_jet.inv (by norm_num)).congr_params rfl (by norm_num) (by norm_num) (by norm_num)
  let lam1_fn : ℝ → ℝ := fun ε => (17 + ε ^ 2 + R_fn ε) / 2
  let lam2_fn : ℝ → ℝ := fun ε => (17 + ε ^ 2 - R_fn ε) / 2
  have htr_jet : HasQuadJet (fun ε => 17 + ε ^ 2) 17 0 1 :=
    (hasQuadJet_poly 17 0 1).congr_params (by funext ε; ring) rfl rfl rfl
  have hlam1_jet : HasQuadJet lam1_fn 16 (-8 / 5) (37 / 125) :=
    ((htr_jet.add hR_jet).const_mul (1 / 2)).congr_params
      (by funext ε; dsimp [lam1_fn]; ring) (by norm_num) (by norm_num) (by norm_num)
  have hlam2_jet : HasQuadJet lam2_fn 1 (8 / 5) (88 / 125) :=
    ((htr_jet.sub hR_jet).const_mul (1 / 2)).congr_params
      (by funext ε; dsimp [lam2_fn]; ring) (by norm_num) (by norm_num) (by norm_num)
  have hw1_jet : HasQuadJet (fun ε => (13 - lam2_fn ε) * (R_fn ε)⁻¹)
      (4 / 5) (8 / 125) (-36 / 3125) := by
    have h13 : HasQuadJet (fun ε => 13 - lam2_fn ε) 12 (-8 / 5) (-88 / 125) :=
      ((hasQuadJet_poly 13 0 0).sub hlam2_jet).congr_params
        (by funext ε; ring) (by norm_num) (by norm_num) (by norm_num)
    exact (h13.mul hRinv_jet).congr_params rfl (by norm_num) (by norm_num) (by norm_num)
  have hw2_jet : HasQuadJet (fun ε => (lam1_fn ε - 13) * (R_fn ε)⁻¹)
      (1 / 5) (-8 / 125) (36 / 3125) := by
    have h13 : HasQuadJet (fun ε => lam1_fn ε - 13) 3 (-8 / 5) (37 / 125) :=
      (hlam1_jet.sub (hasQuadJet_poly 13 0 0)).congr_params
        (by funext ε; ring) (by norm_num) (by norm_num) (by norm_num)
    exact (h13.mul hRinv_jet).congr_params rfl (by norm_num) (by norm_num) (by norm_num)
  set t : ℝ := Real.exp (p * Real.log 4)
  have h16_pow : (16 : ℝ) ^ (p / 2) = t := by
    dsimp [t]
    rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 16)]
    have hlog : Real.log 16 = 2 * Real.log 4 := by
      rw [show (16 : ℝ) = (4 : ℝ) ^ (2 : ℕ) by norm_num, Real.log_pow]; norm_num
    rw [hlog]; congr 1; ring
  have hl1_norm : HasQuadJet (fun ε => (1 / 16 : ℝ) * lam1_fn ε) 1 (-1 / 10) (37 / 2000) :=
    (hlam1_jet.const_mul (1 / 16)).congr_params rfl (by norm_num) (by norm_num) (by norm_num)
  have hl1_pow_norm := hl1_norm.rpow_pos (p / 2) (by norm_num)
  simp only [Real.one_rpow, mul_one] at hl1_pow_norm
  have hl1_pow_jet : HasQuadJet (fun ε => (lam1_fn ε) ^ (p / 2))
      t
      (t * (-(p / 20)))
      (t * ((p / 2) * (37 / 2000) + ((p / 2) * (p / 2 - 1) / 2) * (-1 / 10) ^ 2)) := by
    have hmul := hl1_pow_norm.const_mul t
    have heq_fn : (fun ε => t * ((1 / 16 : ℝ) * lam1_fn ε) ^ (p / 2)) =
        (fun ε => (lam1_fn ε) ^ (p / 2)) := by
      funext ε
      have hnn : 0 ≤ lam1_fn ε := by
        dsimp [lam1_fn, R_fn]; linarith [sq_nonneg ε, Real.sqrt_nonneg (D_fn ε)]
      calc t * ((1 / 16 : ℝ) * lam1_fn ε) ^ (p / 2)
          = (16 : ℝ) ^ (p / 2) * ((1 / 16 : ℝ) ^ (p / 2) * (lam1_fn ε) ^ (p / 2)) := by
              rw [← h16_pow, Real.mul_rpow (by norm_num) hnn]
        _ = ((16 : ℝ) * (1 / 16 : ℝ)) ^ (p / 2) * (lam1_fn ε) ^ (p / 2) := by
              rw [← mul_assoc, ← Real.mul_rpow (by norm_num) (by norm_num)]
        _ = (lam1_fn ε) ^ (p / 2) := by
              rw [show (16 : ℝ) * (1 / 16 : ℝ) = 1 by norm_num, Real.one_rpow, one_mul]
    exact hmul.congr_params heq_fn (by ring) (by ring) (by ring)
  have hl2_pow_jet : HasQuadJet (fun ε => (lam2_fn ε) ^ (p / 2))
      1
      ((p / 2) * (8 / 5))
      ((p / 2) * (88 / 125) + ((p / 2) * (p / 2 - 1) / 2) * (8 / 5) ^ 2) := by
    have hr := hlam2_jet.rpow_pos (p / 2) (by norm_num)
    simp only [Real.one_rpow, mul_one] at hr
    exact hr.congr_params rfl rfl (by ring) (by ring)
  set lam0 : ℝ := (4 * t + 1) / 5
  have ht_pos : 0 < t := Real.exp_pos _
  have hlam0_pos : 0 < lam0 := by dsimp [lam0]; positivity
  set mu1_c1 : ℝ := (4 / 5) * (t * (-(p / 20))) + (8 / 125) * t +
      ((1 / 5) * ((p / 2) * (8 / 5)) + (-8 / 125) * 1)
  set mu1_c2 : ℝ :=
      ((4 / 5) * (t * ((p / 2) * (37 / 2000) + ((p / 2) * (p / 2 - 1) / 2) * (-1 / 10) ^ 2)) +
        (8 / 125) * (t * (-(p / 20))) + (-36 / 3125) * t) +
      ((1 / 5) * ((p / 2) * (88 / 125) + ((p / 2) * (p / 2 - 1) / 2) * (8 / 5) ^ 2) +
        (-8 / 125) * ((p / 2) * (8 / 5)) + (36 / 3125) * 1)
  have hmu1_jet : HasQuadJet (mu1RegimeI p) lam0 mu1_c1 mu1_c2 := by
    have hcomb := (hw1_jet.mul hl1_pow_jet).add (hw2_jet.mul hl2_pow_jet)
    have heq_fn : (fun ε => (13 - lam2_fn ε) * (R_fn ε)⁻¹ * (lam1_fn ε) ^ (p / 2) +
        (lam1_fn ε - 13) * (R_fn ε)⁻¹ * (lam2_fn ε) ^ (p / 2)) = mu1RegimeI p := by
      funext ε; unfold mu1RegimeI; dsimp [lam1_fn, lam2_fn, R_fn, D_fn]; ring
    exact hcomb.congr_params heq_fn (by dsimp [lam0]; ring) rfl rfl
  have hg_mu1_jet := hmu1_jet.rpow_pos (1 / p) hlam0_pos
  have ha2_eq :
      (1 / p) * lam0 ^ ((1 / p) - 1) * mu1_c2 +
        ((1 / p) * ((1 / p) - 1) / 2) * lam0 ^ ((1 / p) - 2) * mu1_c1 ^ 2 =
      gppRegimeI p / 2 := by
    have hr1 : lam0 ^ ((1 / p) - 1) = lam0 * lam0 ^ ((1 / p) - 2) := by
      calc lam0 ^ ((1 / p) - 1) = lam0 ^ ((1 : ℝ) + ((1 / p) - 2)) := by ring_nf
        _ = lam0 ^ (1 : ℝ) * lam0 ^ ((1 / p) - 2) := Real.rpow_add hlam0_pos 1 _
        _ = lam0 * lam0 ^ ((1 / p) - 2) := by rw [Real.rpow_one]
    have hr2 : lam0 ^ ((1 / p) - 2) = (Real.exp ((2 - 1 / p) * Real.log lam0))⁻¹ := by
      rw [Real.rpow_def_of_pos hlam0_pos,
        show Real.log lam0 * (1 / p - 2) = -((2 - 1 / p) * Real.log lam0) by ring, Real.exp_neg]
    rw [hr1, hr2]
    unfold gppRegimeI numPyth k2Pyth k1Pyth k0Pyth
    change (1 / p) * (lam0 * (Real.exp ((2 - 1 / p) * Real.log lam0))⁻¹) * mu1_c2 +
      ((1 / p) * ((1 / p) - 1) / 2) * (Real.exp ((2 - 1 / p) * Real.log lam0))⁻¹ * mu1_c1 ^ 2 =
      (16 * (10 * p ^ 2 - 27 * p + 4) / 15625 * t ^ 2 +
        (7225 * p ^ 3 - 13225 * p ^ 2 + 2976 * p - 512) / 62500 * t +
        8 * (5 * p ^ 2 - 39 * p + 8) / 15625) /
      (p ^ 2 * Real.exp ((2 - 1 / p) * Real.log lam0)) / 2
    have hexp_ne : Real.exp ((2 - 1 / p) * Real.log lam0) ≠ 0 := Real.exp_ne_zero _
    dsimp [lam0, mu1_c1, mu1_c2]
    field_simp [hp_ne, hexp_ne]
    ring
  rw [ha2_eq] at hg_mu1_jet
  have hOp_jet : HasQuadJet (fun ε => symModOpNorm2 p (matX0Pyth + ε • matE22))
      (lam0 ^ (1 / p))
      ((1 / p) * lam0 ^ ((1 / p) - 1) * mu1_c1)
      (gppRegimeI p / 2) :=
    hasQuadJet_congr_nhds hg_mu1_jet (by norm_num : (0 : ℝ) < 1)
      (fun ε hε => symModOpNorm2_regimeI_eq hp1 hε)
  have ha2_neg : gppRegimeI p / 2 < 0 := by linarith [regime_I_curvature_neg hp1 hp2]
  rcases exists_midpoint_violation_of_hasQuadJet_neg (symModOpNorm2 p) matX0Pyth matE22
    (symModOpNorm2_add_self hp1 matX0Pyth) hOp_jet ha2_neg with ⟨ε, _, hviol⟩
  exact ⟨matX0Pyth + ε • matE22, matX0Pyth - ε • matE22, hviol⟩

def matY0 : Mat2 := mkMat2 3 4 0 0
def matKp (p : ℝ) : Mat2 := mkMat2 0 0 (3 - 4 * p) (4 + 3 * p)
def matRegimeII (p ε : ℝ) : Mat2 := matY0 + ε • matKp p

theorem regime_II_matrix_counterexample {p : ℝ} (hp : 2 < p) :
    ∃ A B : Mat2, symModOpNorm2 p A + symModOpNorm2 p B < symModOpNorm2 p (A + B) := by
  have hp1 : 1 ≤ p := by linarith
  have hp_pos : 0 < p := by linarith
  have hp_ne : p ≠ 0 := ne_of_gt hp_pos
  let d_norm : ℝ → ℝ := fun ε => (1 + (1 - p ^ 2) * ε ^ 2) ^ 2 + 4 * p ^ 2 * ε ^ 4
  have hd_norm_pos : ∀ ε : ℝ, |ε| < 1 / (1 + p ^ 2) → 0 < d_norm ε := by
    intro ε hε
    have hε_lt : |ε| < 1 / (1 + p ^ 2) := hε
    have hden_pos : 0 < 1 + p ^ 2 := by positivity
    have hε2_lt : ε ^ 2 < 1 / (1 + p ^ 2) ^ 2 := by
      have hm : |ε| * |ε| < (1 / (1 + p ^ 2)) * (1 / (1 + p ^ 2)) :=
        mul_lt_mul'' hε_lt hε_lt (abs_nonneg ε) (abs_nonneg ε)
      have hlhs : |ε| * |ε| = ε ^ 2 := by
        calc |ε| * |ε| = |ε| ^ 2 := by ring
          _ = ε ^ 2 := sq_abs ε
      have hrhs : (1 / (1 + p ^ 2)) * (1 / (1 + p ^ 2)) = 1 / (1 + p ^ 2) ^ 2 := by
        rw [div_mul_div_comm, one_mul, ← sq]
      linarith
    have h1_pos : 0 < 1 + (1 - p ^ 2) * ε ^ 2 := by
      have hp2_le : (p ^ 2 - 1) * ε ^ 2 < 1 := by
        have h1 : (p ^ 2 - 1) * ε ^ 2 ≤ (1 + p ^ 2) * ε ^ 2 :=
          mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg ε)
        have h2 : (1 + p ^ 2) * ε ^ 2 < (1 + p ^ 2) * (1 / (1 + p ^ 2) ^ 2) :=
          mul_lt_mul_of_pos_left hε2_lt hden_pos
        have h3 : (1 + p ^ 2) * (1 / (1 + p ^ 2) ^ 2) ≤ 1 := by
          rw [mul_one_div, div_le_one (sq_pos_of_pos hden_pos)]
          nlinarith [hden_pos]
        linarith
      linarith
    dsimp [d_norm]
    nlinarith [sq_pos_of_pos h1_pos, sq_nonneg (2 * p * ε ^ 2)]
  have hd_norm_jet : HasQuadJet d_norm 1 0 (2 * (1 - p ^ 2)) := by
    have heq : d_norm = fun ε =>
        1 + 0 * ε + (2 * (1 - p ^ 2)) * ε ^ 2 + 0 * ε ^ 3 + ((1 - p ^ 2) ^ 2 + 4 * p ^ 2) * ε ^ 4 := by
      funext ε; dsimp [d_norm]; ring
    rw [heq]; exact hasQuadJet_poly_quartic 1 0 (2 * (1 - p ^ 2)) 0 ((1 - p ^ 2) ^ 2 + 4 * p ^ 2)
  let r_norm : ℝ → ℝ := fun ε => Real.sqrt (d_norm ε)
  have hr_norm_jet : HasQuadJet r_norm 1 0 (1 - p ^ 2) := by
    have hs := hd_norm_jet.sqrt (by norm_num)
    rw [Real.sqrt_one] at hs
    exact hs.congr_params rfl rfl (by ring) (by ring)
  have hrinv_jet : HasQuadJet (fun ε => (r_norm ε)⁻¹) 1 0 (p ^ 2 - 1) :=
    (hr_norm_jet.inv (by norm_num)).congr_params rfl (by ring) (by ring) (by ring)
  let l1_norm : ℝ → ℝ := fun ε => (1 + (1 + p ^ 2) * ε ^ 2 + r_norm ε) / 2
  let l2_norm : ℝ → ℝ := fun ε => (1 + (1 + p ^ 2) * ε ^ 2 - r_norm ε) / 2
  have htr_norm_jet : HasQuadJet (fun ε => 1 + (1 + p ^ 2) * ε ^ 2) 1 0 (1 + p ^ 2) :=
    (hasQuadJet_poly 1 0 (1 + p ^ 2)).congr_params (by funext ε; ring) rfl rfl rfl
  have hl1_norm_jet : HasQuadJet l1_norm 1 0 1 :=
    ((htr_norm_jet.add hr_norm_jet).const_mul (1 / 2)).congr_params
      (by funext ε; dsimp [l1_norm]; ring) (by norm_num) (by norm_num) (by ring)
  have hl1_pow_jet : HasQuadJet (fun ε => (l1_norm ε) ^ (p / 2)) 1 0 (p / 2) := by
    have hr := hl1_norm_jet.rpow_pos (p / 2) (by norm_num)
    simp only [Real.one_rpow, mul_zero, zero_pow (by decide : 2 ≠ 0), add_zero, mul_one] at hr
    exact hr
  have hl2_pow_jet : HasQuadJet (fun ε => (l2_norm ε) ^ (p / 2)) 0 0 0 := by
    have hl2_0 : (l2_norm 0) ^ (p / 2) = 0 := by
      have h0 : l2_norm 0 = 0 := by dsimp [l2_norm, r_norm, d_norm]; simp
      rw [h0, Real.zero_rpow (by linarith)]
    refine hasQuadJet_zero_of_abs_le_rpow (C := (2 * p ^ 2) ^ (p / 2))
      (δ := 1 / (1 + p ^ 2)) (p := p) hl2_0
      (Real.rpow_nonneg (by positivity : 0 ≤ 2 * p ^ 2) (p / 2))
      (div_pos (by norm_num) (by positivity : 0 < 1 + p ^ 2)) hp ?_
    intro ε _
    have hprod : l1_norm ε * l2_norm ε = p ^ 2 * ε ^ 2 := by
      dsimp [l1_norm, l2_norm, r_norm]
      have hsq : (Real.sqrt (d_norm ε)) ^ 2 = d_norm ε :=
        Real.sq_sqrt (by dsimp [d_norm]; positivity)
      calc (1 + (1 + p ^ 2) * ε ^ 2 + Real.sqrt (d_norm ε)) / 2 *
            ((1 + (1 + p ^ 2) * ε ^ 2 - Real.sqrt (d_norm ε)) / 2)
          = ((1 + (1 + p ^ 2) * ε ^ 2) ^ 2 - (Real.sqrt (d_norm ε)) ^ 2) / 4 := by ring
        _ = ((1 + (1 + p ^ 2) * ε ^ 2) ^ 2 - d_norm ε) / 4 := by rw [hsq]
        _ = p ^ 2 * ε ^ 2 := by dsimp [d_norm]; ring
    have hl1_ge : 1 / 2 ≤ l1_norm ε := by
      dsimp [l1_norm, r_norm]
      linarith [Real.sqrt_nonneg (d_norm ε), mul_nonneg (by positivity : 0 ≤ 1 + p ^ 2) (sq_nonneg ε)]
    have hl2_nn : 0 ≤ l2_norm ε := by
      have hnn : 0 ≤ l1_norm ε * l2_norm ε := by rw [hprod]; positivity
      exact nonneg_of_mul_nonneg_right hnn (by linarith)
    have hl2_le : l2_norm ε ≤ 2 * p ^ 2 * ε ^ 2 := by
      have hm : (1 / 2) * l2_norm ε ≤ l1_norm ε * l2_norm ε :=
        mul_le_mul_of_nonneg_right hl1_ge hl2_nn
      linarith [hprod]
    rw [abs_of_nonneg (Real.rpow_nonneg hl2_nn _)]
    calc (l2_norm ε) ^ (p / 2)
        ≤ (2 * p ^ 2 * ε ^ 2) ^ (p / 2) :=
          Real.rpow_le_rpow hl2_nn hl2_le (by linarith)
      _ = (2 * p ^ 2) ^ (p / 2) * (ε ^ 2) ^ (p / 2) :=
          Real.mul_rpow (by positivity) (sq_nonneg ε)
      _ = (2 * p ^ 2) ^ (p / 2) * |ε| ^ p := by
          rw [← sq_abs ε, ← Real.rpow_natCast |ε| 2, ← Real.rpow_mul (abs_nonneg ε),
            show ((2 : ℕ) : ℝ) * (p / 2) = p by ring]
  let c1_n : ℝ → ℝ := fun ε => ((l1_norm ε) ^ (p / 2) - (l2_norm ε) ^ (p / 2)) * (r_norm ε)⁻¹
  let c0_n : ℝ → ℝ := fun ε =>
    (l1_norm ε * (l2_norm ε) ^ (p / 2) - l2_norm ε * (l1_norm ε) ^ (p / 2)) * (r_norm ε)⁻¹
  have hc1_jet : HasQuadJet c1_n 1 0 (p / 2 + p ^ 2 - 1) :=
    ((hl1_pow_jet.sub hl2_pow_jet).mul hrinv_jet).congr_params rfl (by ring) (by ring) (by ring)
  have hl2_norm_jet : HasQuadJet l2_norm 0 0 (p ^ 2) :=
    ((htr_norm_jet.sub hr_norm_jet).const_mul (1 / 2)).congr_params
      (by funext ε; dsimp [l2_norm]; ring) (by norm_num) (by norm_num) (by ring)
  have hc0_jet : HasQuadJet c0_n 0 0 (-(p ^ 2)) :=
    (((hl1_norm_jet.mul hl2_pow_jet).sub (hl2_norm_jet.mul hl1_pow_jet)).mul hrinv_jet).congr_params
      rfl (by ring) (by ring) (by ring)
  let A00_n : ℝ → ℝ := fun ε => (17 / 25 : ℝ) + ((3 - 4 * p) ^ 2 / 50) * ε ^ 2
  let A11_n : ℝ → ℝ := fun ε => (8 / 25 : ℝ) + (((4 + 3 * p) ^ 2 + 25 * (1 + p ^ 2)) / 50) * ε ^ 2
  let A01_n : ℝ → ℝ := fun ε => (6 / 25 : ℝ) + (1 / 2 : ℝ) * ε + ((3 - 4 * p) * (4 + 3 * p) / 50) * ε ^ 2
  have hA00_jet : HasQuadJet A00_n (17 / 25) 0 ((3 - 4 * p) ^ 2 / 50) :=
    (hasQuadJet_poly (17 / 25) 0 ((3 - 4 * p) ^ 2 / 50)).congr_params
      (by funext ε; dsimp [A00_n]; ring) rfl rfl rfl
  have hA11_jet : HasQuadJet A11_n (8 / 25) 0 (((4 + 3 * p) ^ 2 + 25 * (1 + p ^ 2)) / 50) :=
    (hasQuadJet_poly (8 / 25) 0 (((4 + 3 * p) ^ 2 + 25 * (1 + p ^ 2)) / 50)).congr_params
      (by funext ε; dsimp [A11_n]; ring) rfl rfl rfl
  have hA01_jet : HasQuadJet A01_n (6 / 25) (1 / 2) ((3 - 4 * p) * (4 + 3 * p) / 50) :=
    hasQuadJet_poly _ _ _
  let N00 : ℝ → ℝ := fun ε => c1_n ε * A00_n ε + c0_n ε
  let N11 : ℝ → ℝ := fun ε => c1_n ε * A11_n ε + c0_n ε
  let N01 : ℝ → ℝ := fun ε => c1_n ε * A01_n ε
  have hN00_jet : HasQuadJet N00 (17 / 25) 0 (-1 / 2 - (7 / 50) * p) :=
    ((hc1_jet.mul hA00_jet).add hc0_jet).congr_params rfl (by ring) (by ring) (by ring)
  have hN11_jet : HasQuadJet N11 (8 / 25) 0 (1 / 2 + (16 / 25) * p) :=
    ((hc1_jet.mul hA11_jet).add hc0_jet).congr_params rfl (by ring) (by ring) (by ring)
  have hN01_jet : HasQuadJet N01 (6 / 25) (1 / 2) (-(1 / 50) * p) :=
    (hc1_jet.mul hA01_jet).congr_params rfl (by ring) (by ring) (by ring)
  let discN : ℝ → ℝ := fun ε => (N00 ε - N11 ε) ^ 2 + 4 * (N01 ε) ^ 2
  have hdiscN_jet : HasQuadJet discN (9 / 25) (24 / 25) (7 / 25 - (3 / 5) * p) := by
    have hd := hN00_jet.sub hN11_jet
    have hsq1 := (hd.mul hd).congr_params (g := fun ε => (N00 ε - N11 ε) ^ 2)
      (by funext ε; ring) rfl rfl rfl
    have hsq2 := ((hN01_jet.mul hN01_jet).const_mul 4).congr_params
      (g := fun ε => 4 * (N01 ε) ^ 2) (by funext ε; ring) rfl rfl rfl
    exact (hsq1.add hsq2).congr_params rfl (by ring) (by ring) (by ring)
  have hsqrtN_jet : HasQuadJet (fun ε => Real.sqrt (discN ε)) (3 / 5) (4 / 5) (-3 / 10 - (1 / 2) * p) := by
    have hs := hdiscN_jet.sqrt (by norm_num)
    have h925 : Real.sqrt (9 / 25) = 3 / 5 := by
      rw [show (9 / 25 : ℝ) = (3 / 5 : ℝ) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    rw [h925] at hs
    exact hs.congr_params rfl rfl (by ring) (by ring)
  let eigN : ℝ → ℝ := fun ε => (N00 ε + N11 ε + Real.sqrt (discN ε)) / 2
  have heigN_jet : HasQuadJet eigN (4 / 5) (2 / 5) (-3 / 20) :=
    (((hN00_jet.add hN11_jet).add hsqrtN_jet).const_mul (1 / 2)).congr_params
      (by funext ε; dsimp [eigN]; ring) (by norm_num) (by norm_num) (by ring)
  have hg_norm_jet := (heigN_jet.rpow_pos (1 / p) (by norm_num)).const_mul 5
  have ha2_eq :
      5 * ((1 / p) * (4 / 5 : ℝ) ^ ((1 / p) - 1) * (-3 / 20) +
        ((1 / p) * ((1 / p) - 1) / 2) * (4 / 5 : ℝ) ^ ((1 / p) - 2) * (2 / 5) ^ 2) =
      gppRegimeII p / 2 := by
    have h45_pos : (0 : ℝ) < 4 / 5 := by norm_num
    have hexp_eq : Real.exp (Real.log (4 / 5) / p) = (4 / 5 : ℝ) ^ (1 / p) := by
      rw [Real.rpow_def_of_pos h45_pos]; congr 1; ring
    have hr1 : (4 / 5 : ℝ) ^ ((1 / p) - 1) = (5 / 4 : ℝ) * (4 / 5 : ℝ) ^ (1 / p) := by
      have h := Real.rpow_add h45_pos (1 / p) (-1)
      rw [show (1 / p) + (-1 : ℝ) = (1 / p) - 1 by ring, Real.rpow_neg_one] at h
      rw [h]; norm_num; ring
    have hr2 : (4 / 5 : ℝ) ^ ((1 / p) - 2) = (25 / 16 : ℝ) * (4 / 5 : ℝ) ^ (1 / p) := by
      have h := Real.rpow_add h45_pos (1 / p) (-2)
      rw [show (1 / p) + (-2 : ℝ) = (1 / p) - 2 by ring,
        show (-2 : ℝ) = -(2 : ℝ) by norm_num, Real.rpow_neg (le_of_lt h45_pos), Real.rpow_two] at h
      rw [h]; norm_num; ring
    unfold gppRegimeII
    rw [hexp_eq, hr1, hr2]
    field_simp [hp_ne]; ring
  rw [ha2_eq] at hg_norm_jet
  have hOp_eq : ∀ ε : ℝ, |ε| < 1 / (1 + p ^ 2) →
      symModOpNorm2 p (matRegimeII p ε) = 5 * (eigN ε) ^ (1 / p) := by
    intro ε hε
    have hd_pos := hd_norm_pos ε hε
    have hr_pos : 0 < r_norm ε := Real.sqrt_pos.mpr hd_pos
    have hr_ne : r_norm ε ≠ 0 := ne_of_gt hr_pos
    set P := (matRegimeII p ε).transpose * matRegimeII p ε
    set Q := matRegimeII p ε * (matRegimeII p ε).transpose
    have hP00 : P 0 0 = 9 + (3 - 4 * p) ^ 2 * ε ^ 2 := by
      simp [P, matRegimeII, matY0, matKp, mkMat2, Matrix.mul_apply, Matrix.transpose_apply,
        Fin.sum_univ_two]; ring
    have hP11 : P 1 1 = 16 + (4 + 3 * p) ^ 2 * ε ^ 2 := by
      simp [P, matRegimeII, matY0, matKp, mkMat2, Matrix.mul_apply, Matrix.transpose_apply,
        Fin.sum_univ_two]; ring
    have hP01 : P 0 1 = 12 + (3 - 4 * p) * (4 + 3 * p) * ε ^ 2 := by
      simp [P, matRegimeII, matY0, matKp, mkMat2, Matrix.mul_apply, Matrix.transpose_apply,
        Fin.sum_univ_two]; ring
    have hQ00 : Q 0 0 = 25 := by
      simp [Q, matRegimeII, matY0, matKp, mkMat2, Matrix.mul_apply, Matrix.transpose_apply,
        Fin.sum_univ_two]; norm_num
    have hQ11 : Q 1 1 = 25 * (1 + p ^ 2) * ε ^ 2 := by
      simp [Q, matRegimeII, matY0, matKp, mkMat2, Matrix.mul_apply, Matrix.transpose_apply,
        Fin.sum_univ_two]; ring
    have hQ01 : Q 0 1 = 25 * ε := by
      simp [Q, matRegimeII, matY0, matKp, mkMat2, Matrix.mul_apply, Matrix.transpose_apply,
        Fin.sum_univ_two]; ring
    have hDiscP : symDisc2 P = 625 * d_norm ε := by
      unfold symDisc2; rw [hP00, hP11, hP01]; dsimp [d_norm]; ring
    have hDiscQ : symDisc2 Q = 625 * d_norm ε := by
      unfold symDisc2; rw [hQ00, hQ11, hQ01]; dsimp [d_norm]; ring
    have hRP : Real.sqrt (symDisc2 P) = 25 * r_norm ε := by
      rw [hDiscP, Real.sqrt_mul (by norm_num), show Real.sqrt 625 = 25 by
        (rw [show (625 : ℝ) = 25 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)])]
    have hRQ : Real.sqrt (symDisc2 Q) = 25 * r_norm ε := by
      rw [hDiscQ, Real.sqrt_mul (by norm_num), show Real.sqrt 625 = 25 by
        (rw [show (625 : ℝ) = 25 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)])]
    have h25r_ne : 25 * r_norm ε ≠ 0 := mul_ne_zero (by norm_num) hr_ne
    have hMaxP : symEigMax2 P = 25 * l1_norm ε := by
      unfold symEigMax2; rw [hP00, hP11, hRP]; dsimp [l1_norm]; ring
    have hMinP : symEigMin2 P = 25 * l2_norm ε := by
      unfold symEigMin2; rw [hP00, hP11, hRP]; dsimp [l2_norm]; ring
    have hMaxQ : symEigMax2 Q = 25 * l1_norm ε := by
      unfold symEigMax2; rw [hQ00, hQ11, hRQ]; dsimp [l1_norm]; ring
    have hMinQ : symEigMin2 Q = 25 * l2_norm ε := by
      unfold symEigMin2; rw [hQ00, hQ11, hRQ]; dsimp [l2_norm]; ring
    have hl1_nn : 0 ≤ l1_norm ε := by
      have h := (symEigMin2_gram_nonneg (matRegimeII p ε)).2
      rw [hMaxP] at h; linarith
    have hl2_nn : 0 ≤ l2_norm ε := by
      have h := (symEigMin2_gram_nonneg (matRegimeII p ε)).1
      rw [hMinP] at h; linarith
    set c5p : ℝ := (25 : ℝ) ^ (p / 2)
    have hc5p_nn : 0 ≤ c5p := Real.rpow_nonneg (by norm_num) _
    have hpow1 : (25 * l1_norm ε) ^ (p / 2) = c5p * (l1_norm ε) ^ (p / 2) :=
      Real.mul_rpow (by norm_num) hl1_nn
    have hpow2 : (25 * l2_norm ε) ^ (p / 2) = c5p * (l2_norm ε) ^ (p / 2) :=
      Real.mul_rpow (by norm_num) hl2_nn
    have hP_pow : psdPow2 (p / 2) P =
        ((((25 * l1_norm ε) ^ (p / 2) - (25 * l2_norm ε) ^ (p / 2)) / (25 * r_norm ε)) • P) +
          ((((25 * l1_norm ε) * ((25 * l2_norm ε) ^ (p / 2)) -
            (25 * l2_norm ε) * ((25 * l1_norm ε) ^ (p / 2))) / (25 * r_norm ε)) • (1 : Mat2)) := by
      unfold psdPow2
      rw [hRP, hMaxP, hMinP]
      dsimp only
      rw [if_neg h25r_ne]
    have hQ_pow : psdPow2 (p / 2) Q =
        ((((25 * l1_norm ε) ^ (p / 2) - (25 * l2_norm ε) ^ (p / 2)) / (25 * r_norm ε)) • Q) +
          ((((25 * l1_norm ε) * ((25 * l2_norm ε) ^ (p / 2)) -
            (25 * l2_norm ε) * ((25 * l1_norm ε) ^ (p / 2))) / (25 * r_norm ε)) • (1 : Mat2)) := by
      unfold psdPow2
      rw [hRQ, hMaxQ, hMinQ]
      dsimp only
      rw [if_neg h25r_ne]
    set M := symModMeanPow2 p (matRegimeII p ε)
    have hM_eq : M = (1 / 2 : ℝ) • (psdPow2 (p / 2) P + psdPow2 (p / 2) Q) := rfl
    have hM00 : M 0 0 = c5p * N00 ε := by
      rw [hM_eq, hP_pow, hQ_pow]
      simp only [Matrix.smul_apply, Matrix.add_apply, Matrix.one_apply, ↓reduceIte, smul_eq_mul,
        hpow1, hpow2, hP00, hQ00]
      dsimp [N00, c1_n, c0_n, A00_n]
      field_simp [hr_ne]; ring
    have hM11 : M 1 1 = c5p * N11 ε := by
      rw [hM_eq, hP_pow, hQ_pow]
      simp only [Matrix.smul_apply, Matrix.add_apply, Matrix.one_apply, ↓reduceIte, smul_eq_mul,
        hpow1, hpow2, hP11, hQ11]
      dsimp [N11, c1_n, c0_n, A11_n]
      field_simp [hr_ne]; ring
    have hM01 : M 0 1 = c5p * N01 ε := by
      rw [hM_eq, hP_pow, hQ_pow]
      simp only [Matrix.smul_apply, Matrix.add_apply, Matrix.one_apply, smul_eq_mul,
        show ¬((0 : Fin 2) = 1) by decide, ↓reduceIte, hpow1, hpow2, hP01, hQ01]
      dsimp [N01, c1_n, A01_n]
      field_simp [hr_ne]; ring
    have hEigM : symEigMax2 M = c5p * eigN ε := by
      unfold symEigMax2 symDisc2
      rw [hM00, hM11, hM01,
        show (c5p * N00 ε - c5p * N11 ε) ^ 2 + 4 * (c5p * N01 ε) ^ 2 = c5p ^ 2 * discN ε by
          (dsimp [discN]; ring),
        Real.sqrt_mul (sq_nonneg c5p), Real.sqrt_sq hc5p_nn]
      dsimp [eigN]; ring
    have heigN_nn : 0 ≤ eigN ε := by
      have hc5p_pos : 0 < c5p := Real.rpow_pos_of_pos (by norm_num) _
      have htr_nn : 0 ≤ M 0 0 + M 1 1 := by
        have hg1 := symEigMin2_gram_nonneg (matRegimeII p ε)
        have hg2 := symEigMin2_gram_nonneg (matRegimeII p ε).transpose
        rw [Matrix.transpose_transpose] at hg2
        have ht1 := psdPow2_trace_nonneg (r := p / 2) hg1.1 hg1.2
        have ht2 := psdPow2_trace_nonneg (r := p / 2) hg2.1 hg2.2
        rw [hM_eq]
        simp only [Matrix.smul_apply, Matrix.add_apply, smul_eq_mul]
        have h1 : trace2 (psdPow2 (p / 2) P) = symEigMax2 P ^ (p / 2) + symEigMin2 P ^ (p / 2) := by
          rw [ht1.2, hRP, if_neg h25r_ne]
        have h2 : trace2 (psdPow2 (p / 2) Q) = symEigMax2 Q ^ (p / 2) + symEigMin2 Q ^ (p / 2) := by
          rw [ht2.2, hRQ, if_neg h25r_ne]
        unfold trace2 at h1 h2
        linarith [ht1.1, ht2.1]
      have hEigM_nn : 0 ≤ symEigMax2 M := by
        unfold symEigMax2; linarith [Real.sqrt_nonneg (symDisc2 M), htr_nn]
      rw [hEigM] at hEigM_nn
      exact nonneg_of_mul_nonneg_right hEigM_nn hc5p_pos
    unfold symModOpNorm2
    rw [hEigM, Real.mul_rpow hc5p_nn heigN_nn]
    have hc5_eq : c5p ^ (1 / p) = 5 := by
      dsimp [c5p]
      rw [← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 25)]
      have hexp : (p / 2) * (1 / p) = (1 / 2 : ℝ) := by field_simp [hp_ne]
      rw [hexp, ← Real.sqrt_eq_rpow, show (25 : ℝ) = 5 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    rw [hc5_eq]
  have hOp_jet := hasQuadJet_congr_nhds hg_norm_jet
    (div_pos (by norm_num) (by positivity : 0 < 1 + p ^ 2)) hOp_eq
  have ha2_neg : gppRegimeII p / 2 < 0 := by linarith [regime_II_curvature_neg hp]
  rcases exists_midpoint_violation_of_hasQuadJet_neg (symModOpNorm2 p) matY0 (matKp p)
    (symModOpNorm2_add_self hp1 matY0) hOp_jet ha2_neg with ⟨ε, _, hviol⟩
  exact ⟨matY0 + ε • matKp p, matY0 - ε • matKp p, hviol⟩

theorem symModOpNorm2_universal_breakdown {p : ℝ} (hp : 1 ≤ p) (hne : p ≠ 2) :
    ∃ A B : Mat2, symModOpNorm2 p A + symModOpNorm2 p B < symModOpNorm2 p (A + B) := by
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · exact regime_I_matrix_counterexample hp hlt
  · exact regime_II_matrix_counterexample hgt

end SymmetricModulusNorms
