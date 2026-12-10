import PatlangInclusionDepth.ChainAndEqualLength
import Mathlib.Data.Fintype.Basic
import Mathlib.Data.Fintype.Card

/-!
# Theorem N2: Sharp Linear Alphabet-Threshold Resolution of Question 2
# and Universal All-`σ` Zimin `Z₂` Non-Morphic Phase Transition

Proves with `0 sorry`:
1. **Two-Fresh-Letter Constant Containment (`patConsts_sub_of_two_fresh`)**:
   If `L_α(p) ⊆ L_α(q)` and there exist two distinct letters `a ≠ b` outside `patConsts p`,
   then `patConsts q ⊆ patConsts p`.
2. **Fresh-Injection Morphic Rigidity (`morphic_of_fresh_injection`)**:
   If `L_α(p) ⊆ L_α(q)` and there exists `inj : Nat → α` injective on `patVars p` avoiding
   `patConsts p ∪ patConsts q`, then `IsMorphic q p` (`∃ φ, applyMorph φ q = p`).
3. **Unconditional Resolution of Wei Luo's Question 2 Above Linear Alphabet Size
   (`exact_inclusion_depth_above_alphabet_threshold` & `exact_inclusion_depth_terminal_free`)**:
   For any finite alphabet `α` with `Fintype.card α ≥ max (|p| + |symb(p)|) (|symb(p)| + 2)`
   (and `Fintype.card α ≥ max |p| 2` when `p` is terminal-free), every link in every strict
   inclusion chain from `L_α(x₀)` to `L_α(p)` is morphic and `ID_α(p) = 2|p| - #var(p) - 1`.
4. **Sharp Universal Non-Morphic Zimin `Z₂` Family (`zimin2_universal_nonmorphic_strict_inclusion`)**:
   For **every** finite alphabet `α` of cardinality `σ = Fintype.card α ≥ 2`,
   `p_σ = regPatFrom α 0 (2σ + 3)` and `q_Z2 = [var 0, var 1, var 2, var 1, var 3]` (`y₁ u₁ u₂ u₁ y₂`)
   satisfy `L_α(p_σ) ⊂ L_α(q_Z2)`, `¬ IsMorphic q_Z2 p_σ`, and `luoMeasure q_Z2 = 6 < 2σ + 3 = luoMeasure p_σ`,
   with tightness at length `2σ + 2` (`zimin2_threshold_tight_at_2sigma_add_2`), plus the binary
   case-split non-morphic strict inclusion `L_Bool(z₀ z₁ 0 1 z₂) ⊂ L_Bool(x y₁ x y₂)`.
-/

namespace PatlangInclusionDepth

/-! ### 1. Constant Containment and Fresh-Injection Morphic Extraction -/

theorem mem_evalPat_of_mem_patConsts {α : Type} [DecidableEq α] {c : α} {q : List (Sym α)}
    (hc : c ∈ patConsts q) (h : GroundSubst α) :
    c ∈ evalPat h q := by
  rw [mem_patConsts_iff] at hc
  induction q with
  | nil => cases hc
  | cons s rest ih =>
      simp only [List.mem_cons] at hc
      simp only [evalPat_cons, List.mem_append]
      rcases hc with rfl | htail
      · exact Or.inl (by simp [evalSym])
      · exact Or.inr (ih htail)

theorem mem_map_evalUnitSym_const_sub {α : Type} [DecidableEq α] (a : α) (p : List (Sym α))
    {c : α} (hc : c ∈ p.map (evalUnitSym (fun _ => a))) :
    c = a ∨ c ∈ patConsts p := by
  induction p with
  | nil => simp at hc
  | cons s rest ih =>
      simp only [List.map_cons, List.mem_cons] at hc
      cases s with
      | const d =>
          simp only [evalUnitSym] at hc
          rcases hc with rfl | hrest
          · exact Or.inr (by simp [patConsts])
          · rcases ih hrest with rfl | hcp
            · exact Or.inl rfl
            · exact Or.inr (by simp [patConsts, hcp])
      | var _ =>
          simp only [evalUnitSym] at hc
          rcases hc with rfl | hrest
          · exact Or.inl rfl
          · rcases ih hrest with rfl | hcp
            · exact Or.inl rfl
            · exact Or.inr (by simp [patConsts, hcp])

/-- **Two-Fresh-Letter Constant Containment Lemma**:
    If `L_α(p) ⊆ L_α(q)` and two distinct letters `a ≠ b` lie outside `patConsts p`,
    then `patConsts q ⊆ patConsts p`. -/
theorem patConsts_sub_of_two_fresh {α : Type} [DecidableEq α] {p q : List (Sym α)}
    (hsub : patLang α p ⊆ patLang α q)
    {a b : α} (hab : a ≠ b) (ha : a ∉ patConsts p) (hb : b ∉ patConsts p) :
    patConsts q ⊆ patConsts p := by
  intro c hc
  have hmem_a : evalPat (unitSubst (fun _ => a)) p ∈ patLang α q :=
    hsub ⟨unitSubst (fun _ => a), rfl⟩
  rcases hmem_a with ⟨ha_sub, h_eq_a⟩
  have hca : c ∈ p.map (evalUnitSym (fun _ => a)) := by
    rw [← evalPat_unitSubst, ← h_eq_a]
    exact mem_evalPat_of_mem_patConsts hc ha_sub
  have hmem_b : evalPat (unitSubst (fun _ => b)) p ∈ patLang α q :=
    hsub ⟨unitSubst (fun _ => b), rfl⟩
  rcases hmem_b with ⟨hb_sub, h_eq_b⟩
  have hcb : c ∈ p.map (evalUnitSym (fun _ => b)) := by
    rw [← evalPat_unitSubst, ← h_eq_b]
    exact mem_evalPat_of_mem_patConsts hc hb_sub
  rcases mem_map_evalUnitSym_const_sub a p hca with rfl | hcp
  · rcases mem_map_evalUnitSym_const_sub b p hcb with hba | hcp
    · exact absurd hba hab
    · exact hcp
  · exact hcp

/-- **Fresh-Injection Morphic Rigidity Lemma**:
    If `L_α(p) ⊆ L_α(q)` and `inj : Nat → α` is injective on `patVars p` while avoiding
    `patConsts p ∪ patConsts q`, then `IsMorphic q p`. -/
theorem morphic_of_fresh_injection {α : Type} [DecidableEq α] {p q : List (Sym α)}
    (hsub : patLang α p ⊆ patLang α q)
    (inj : Nat → α)
    (hinj : ∀ x ∈ patVars p, ∀ y ∈ patVars p, inj x = inj y → x = y)
    (havoid_p : ∀ x ∈ patVars p, inj x ∉ patConsts p)
    (havoid_q : ∀ x ∈ patVars p, inj x ∉ patConsts q) :
    IsMorphic q p := by
  classical
  let w_star := evalPat (unitSubst inj) p
  rcases hsub ⟨unitSubst inj, rfl⟩ with ⟨h, hh⟩
  let decode : α → Sym α := fun a =>
    if hex : ∃ x ∈ patVars p, inj x = a then Sym.var (Classical.choose hex)
    else Sym.const a
  have hdec_const_p : ∀ c ∈ patConsts p, decode c = Sym.const c := by
    intro c hc
    dsimp [decode]
    rw [dif_neg]
    rintro ⟨x, hx, hxc⟩
    exact havoid_p x hx (hxc ▸ hc)
  have hdec_const_q : ∀ c ∈ patConsts q, decode c = Sym.const c := by
    intro c hc
    dsimp [decode]
    rw [dif_neg]
    rintro ⟨x, hx, hxc⟩
    exact havoid_q x hx (hxc ▸ hc)
  have hdec_var_p : ∀ x ∈ patVars p, decode (inj x) = Sym.var x := by
    intro x hx
    dsimp [decode]
    have hex : ∃ y ∈ patVars p, inj y = inj x := ⟨x, hx, rfl⟩
    rw [dif_pos hex]
    have hspec := Classical.choose_spec hex
    rw [hinj _ hspec.1 x hx hspec.2]
  have hw_dec : w_star.map decode = p := by
    dsimp [w_star]
    rw [evalPat_unitSubst]
    have hind_p : ∀ p₁ : List (Sym α),
        patVars p₁ ⊆ patVars p → patConsts p₁ ⊆ patConsts p →
        (p₁.map (evalUnitSym inj)).map decode = p₁ := by
      intro p₁
      induction p₁ with
      | nil => intros; rfl
      | cons s rest ih =>
          intro hvp hcp
          cases s with
          | const c =>
              have hc_mem : c ∈ patConsts p := hcp (by simp [patConsts])
              have hcp' : patConsts rest ⊆ patConsts p :=
                fun d hd => hcp (by simp [patConsts, hd])
              simp only [patVars_const] at hvp
              simp [evalUnitSym, hdec_const_p c hc_mem, ih hvp hcp']
          | var x =>
              have hx_mem : x ∈ patVars p := hvp (Finset.mem_insert_self x _)
              have hvp' : patVars rest ⊆ patVars p :=
                fun y hy => hvp (Finset.mem_insert_of_mem hy)
              simp only [patConsts] at hcp
              simp [evalUnitSym, hdec_var_p x hx_mem, ih hvp' hcp]
    exact hind_p p (fun _ h => h) (fun _ h => h)
  let φ : PatMorph α :=
    { toFun := fun y => (h.toFun y).map decode
      nonempty := fun y => by
        have hne := h.nonempty y
        intro hnil
        exact hne (List.map_eq_nil_iff.mp hnil) }
  refine ⟨φ, ?_⟩
  have hind_q : ∀ q₁ : List (Sym α), patConsts q₁ ⊆ patConsts q →
      applyMorph φ q₁ = (evalPat h q₁).map decode := by
    intro q₁
    induction q₁ with
    | nil => intros; rfl
    | cons s rest ih =>
        intro hcq
        cases s with
        | const c =>
            have hc_mem : c ∈ patConsts q := hcq (by simp [patConsts])
            have hcq' : patConsts rest ⊆ patConsts q :=
              fun d hd => hcq (by simp [patConsts, hd])
            simp [applyMorph, applyMorphSym, evalPat, evalSym, hdec_const_q c hc_mem, ih hcq']
        | var y =>
            simp only [patConsts] at hcq
            simp [applyMorph, applyMorphSym, evalPat, evalSym, φ, List.map_append, ih hcq]
  rw [hind_q q (fun _ h => h), hh, hw_dec]

/-- Finite-cardinality injection constructor: whenever `V.card + F.card ≤ Fintype.card α`,
    there exists `inj : Nat → α` injective on `V` such that `∀ x ∈ V, inj x ∉ F`. -/
theorem empty_fresh_injection_counterexample :
    (∅ : Finset Nat).card + (∅ : Finset (Fin 0)).card ≤ Fintype.card (Fin 0) ∧
    ¬ ∃ inj : Nat → Fin 0,
      (∀ x ∈ (∅ : Finset Nat), ∀ y ∈ (∅ : Finset Nat), inj x = inj y → x = y) ∧
      (∀ x ∈ (∅ : Finset Nat), inj x ∉ (∅ : Finset (Fin 0))) := by
  constructor
  · simp
  · rintro ⟨inj, _⟩
    exact Fin.elim0 (inj 0)

theorem exists_fresh_injection_fintype {α : Type} [Fintype α] [DecidableEq α] [Nonempty α]
    (V : Finset Nat) (F : Finset α) (hcard : V.card + F.card ≤ Fintype.card α) :
    ∃ inj : Nat → α,
      (∀ x ∈ V, ∀ y ∈ V, inj x = inj y → x = y) ∧
      (∀ x ∈ V, inj x ∉ F) := by
  induction V using Finset.induction_on with
  | empty =>
      let a0 : α := Classical.choice (inferInstance : Nonempty α)
      exact ⟨fun _ => a0, by simp, by simp⟩
  | @insert x₀ V' hx₀ ih =>
      rw [Finset.card_insert_of_notMem hx₀] at hcard
      rcases ih (by omega) with ⟨inj', hinj', havoid'⟩
      let used : Finset α := F ∪ V'.image inj'
      have hused_card : used.card < (Finset.univ : Finset α).card := by
        have h1 : used.card ≤ F.card + (V'.image inj').card := Finset.card_union_le _ _
        have h2 : (V'.image inj').card ≤ V'.card := Finset.card_image_le
        rw [Finset.card_univ]
        omega
      have hex_a : ∃ a ∈ (Finset.univ : Finset α), a ∉ used := by
        by_contra hall
        push_neg at hall
        have hle : (Finset.univ : Finset α).card ≤ used.card := Finset.card_le_card hall
        omega
      rcases hex_a with ⟨a_new, _, ha_not_used⟩
      have ha_not_F : a_new ∉ F :=
        fun hm => ha_not_used (Finset.mem_union_left _ hm)
      have ha_not_img : ∀ y ∈ V', inj' y ≠ a_new := by
        intro y hy heq
        exact ha_not_used (Finset.mem_union_right _ (Finset.mem_image.mpr ⟨y, hy, heq⟩))
      let inj : Nat → α := fun u => if u = x₀ then a_new else inj' u
      refine ⟨inj, ?_, ?_⟩
      · intro x hx y hy hxy
        rw [Finset.mem_insert] at hx hy
        dsimp [inj] at hxy
        by_cases hxx0 : x = x₀ <;> by_cases hyx0 : y = x₀
        · rw [hxx0, hyx0]
        · subst hxx0
          have hy' : y ∈ V' := hy.resolve_left hyx0
          simp only [↓reduceIte, hyx0] at hxy
          exact absurd hxy.symm (ha_not_img y hy')
        · subst hyx0
          have hx' : x ∈ V' := hx.resolve_left hxx0
          simp only [hxx0, ↓reduceIte] at hxy
          exact absurd hxy (ha_not_img x hx')
        · have hx' : x ∈ V' := hx.resolve_left hxx0
          have hy' : y ∈ V' := hy.resolve_left hyx0
          simp only [hxx0, hyx0, ↓reduceIte] at hxy
          exact hinj' x hx' y hy' hxy
      · intro x hx
        rw [Finset.mem_insert] at hx
        dsimp [inj]
        by_cases hxx0 : x = x₀
        · simp [hxx0, ha_not_F]
        · simp [hxx0, havoid' x (hx.resolve_left hxx0)]

/-- Helper: extract two distinct elements outside `S` whenever `S.card + 2 ≤ Fintype.card α`. -/
theorem exists_two_outside_finset {α : Type} [Fintype α] [DecidableEq α]
    (S : Finset α) (hc : S.card + 2 ≤ Fintype.card α) :
    ∃ a b : α, a ≠ b ∧ a ∉ S ∧ b ∉ S := by
  have h1 : S.card < (Finset.univ : Finset α).card := by rw [Finset.card_univ]; omega
  have hex1 : ∃ a ∈ (Finset.univ : Finset α), a ∉ S := by
    by_contra hall; push_neg at hall
    have := Finset.card_le_card hall; omega
  rcases hex1 with ⟨a, _, ha⟩
  have h2 : (insert a S).card < (Finset.univ : Finset α).card := by
    rw [Finset.card_insert_of_notMem ha, Finset.card_univ]; omega
  have hex2 : ∃ b ∈ (Finset.univ : Finset α), b ∉ insert a S := by
    by_contra hall; push_neg at hall
    have := Finset.card_le_card hall; omega
  rcases hex2 with ⟨b, _, hb⟩
  rw [Finset.mem_insert, not_or] at hb
  exact ⟨a, b, Ne.symm hb.1, ha, hb.2⟩

/-- **Theorem N2 (Part 1a — Unconditional Exact Inclusion Depth Above Linear Alphabet Size)**:
    For any finite alphabet `α` and any non-empty pattern `p`, if
    `Fintype.card α ≥ max (p.length + (patConsts p).card) ((patConsts p).card + 2)`,
    then `ID_α(p) = 2|p| - #var(p) - 1` holds unconditionally. -/
theorem exact_inclusion_depth_above_alphabet_threshold {α : Type} [Fintype α] [DecidableEq α]
    (p : List (Sym α)) (hp : p ≠ [])
    (hcard : max (p.length + (patConsts p).card) ((patConsts p).card + 2) ≤ Fintype.card α) :
    HasExactInclusionDepth α p (luoMeasure p - 1) := by
  have hc2 : (patConsts p).card + 2 ≤ Fintype.card α := le_trans (le_max_right _ _) hcard
  have hc_lin : p.length + (patConsts p).card ≤ Fintype.card α := le_trans (le_max_left _ _) hcard
  rcases exists_two_outside_finset (patConsts p) hc2 with ⟨a0, a1, hne, ha0_p, ha1_p⟩
  letI : Nonempty α := ⟨a0⟩
  refine ⟨constructive_inclusion_chain_exists hne p hp, ?_⟩
  intro k chain ⟨hlen, hhead_lang, hlast_lang, hchain⟩
  -- Along any strict descending chain ending at a language equal to `patLang α p`,
  -- every pattern `r` in the chain satisfies `patLang α p ⊆ patLang α r`!
  -- Hence for every link `patLang α r ⊂ patLang α q`, `r.length ≤ p.length`,
  -- `patConsts r ⊆ patConsts p`, and `patConsts q ⊆ patConsts p`, forcing `IsMorphic q r`!
  have hlink_mono : ∀ {r q : List (Sym α)},
      patLang α p ⊆ patLang α r → patLang α r ⊂ patLang α q →
      luoMeasure q < luoMeasure r := by
    intro r q hpr hrq
    have hpq : patLang α p ⊆ patLang α q := Set.Subset.trans hpr hrq.1
    have hcr : patConsts r ⊆ patConsts p := patConsts_sub_of_two_fresh hpr hne ha0_p ha1_p
    have hcq : patConsts q ⊆ patConsts p := patConsts_sub_of_two_fresh hpq hne ha0_p ha1_p
    have hc_union : patConsts r ∪ patConsts q ⊆ patConsts p := Finset.union_subset hcr hcq
    have hr_len : r.length ≤ p.length := length_le_of_patLang_sub a0 hpr
    have hr_vars : (patVars r).card ≤ p.length := le_trans (patVars_card_le_length r) hr_len
    have hcard_rq : (patVars r).card + (patConsts r ∪ patConsts q).card ≤ Fintype.card α := by
      have hcu : (patConsts r ∪ patConsts q).card ≤ (patConsts p).card :=
        Finset.card_le_card hc_union
      omega
    rcases exists_fresh_injection_fintype (patVars r) (patConsts r ∪ patConsts q) hcard_rq with
      ⟨inj, hinj, havoid⟩
    have hm : IsMorphic q r := morphic_of_fresh_injection hrq.1 inj hinj
      (fun x hx hc => havoid x hx (Finset.mem_union_left _ hc))
      (fun x hx hc => havoid x hx (Finset.mem_union_right _ hc))
    exact morphic_strict_monotonicity hne hm hrq
  -- Induct down the chain!
  cases k with
  | zero => omega
  | succ k' =>
      cases chain with
      | nil => simp at hlen
      | cons c0 tail =>
          cases tail with
          | nil => simp at hlen
          | cons c1 rest =>
              have hsub_chain : ∀ (t : List (List (Sym α))),
                  t ≠ [] →
                  IsDescendingPatChain α t →
                  patLang α (chainLastD [] t) = patLang α p →
                  patLang α p ⊆ patLang α (t.headD []) := by
                intro t
                induction t with
                | nil => intro hne_t; exact absurd rfl hne_t
                | cons u ut ih_t =>
                    intro _ hdt hlt
                    cases ut with
                    | nil =>
                        dsimp [chainLastD] at hlt
                        dsimp
                        rw [hlt]
                    | cons v vt =>
                        rcases hdt with ⟨_, hvu, hd_v⟩
                        have hrec := ih_t (List.cons_ne_nil v vt) hd_v (by simpa [chainLastD] using hlt)
                        dsimp at hrec ⊢
                        exact Set.Subset.trans hrec hvu.1
              have h_mid : ∀ (t : List (List (Sym α))) (prev : List (Sym α)),
                  t ≠ [] →
                  patLang α (t.headD p) ⊂ patLang α prev →
                  IsDescendingPatChain α t →
                  patLang α (chainLastD [] t) = patLang α p →
                  t.length + luoMeasure prev ≤ luoMeasure p := by
                intro t
                induction t with
                | nil => intro _ hne_t; exact absurd rfl hne_t
                | cons u ut ih_t =>
                    intro prev _ hsub_u hdesc_u hlast_u
                    cases ut with
                    | nil =>
                        dsimp [chainLastD] at hlast_u
                        change patLang α u ⊂ patLang α prev at hsub_u
                        rw [hlast_u] at hsub_u
                        have hlt := hlink_mono (fun _ h => h) hsub_u
                        simp only [List.length_singleton]
                        omega
                    | cons v vt =>
                        rcases hdesc_u with ⟨_, hvu, hdesc_v⟩
                        change patLang α u ⊂ patLang α prev at hsub_u
                        have hlast_v : patLang α (chainLastD [] (v :: vt)) = patLang α p := by
                          simpa [chainLastD] using hlast_u
                        have hp_sub_v : patLang α p ⊆ patLang α v :=
                          hsub_chain (v :: vt) (List.cons_ne_nil v vt) hdesc_v hlast_v
                        have hp_sub_u : patLang α p ⊆ patLang α u := Set.Subset.trans hp_sub_v hvu.1
                        have hlt1 := hlink_mono hp_sub_u hsub_u
                        have hrec := ih_t u (List.cons_ne_nil v vt) hvu hdesc_v hlast_v
                        simp only [List.length_cons] at hrec ⊢
                        omega
              rcases hchain with ⟨_, hc1_c0, hdesc_c1⟩
              change patLang α c0 = patLang α [Sym.var 0] at hhead_lang
              rw [hhead_lang] at hc1_c0
              have hlast_c1 : patLang α (chainLastD [] (c1 :: rest)) = patLang α p := by
                simpa [chainLastD] using hlast_lang
              have hbound := h_mid (c1 :: rest) [Sym.var 0] (List.cons_ne_nil c1 rest)
                hc1_c0 hdesc_c1 hlast_c1
              have hv0 : luoMeasure ([Sym.var 0] : List (Sym α)) = 1 := by
                simp [luoMeasure, patVars]
              have hlen_c1 : (c1 :: rest).length = k' + 1 := by
                simp only [List.length_cons] at hlen ⊢; omega
              rw [hv0, hlen_c1] at hbound
              omega

/-- **Corollary N2 (Part 1b — Terminal-Free Linear Alphabet Threshold `|α| ≥ max |p| 2`)**:
    For any terminal-free non-empty pattern `p`, `Fintype.card α ≥ max p.length 2` suffices for
    `ID_α(p) = 2|p| - #var(p) - 1`. -/
theorem exact_inclusion_depth_terminal_free {α : Type} [Fintype α] [DecidableEq α]
    (p : List (Sym α)) (hp : p ≠ []) (htf : IsTerminalFree p)
    (hcard : max p.length 2 ≤ Fintype.card α) :
    HasExactInclusionDepth α p (luoMeasure p - 1) := by
  have hc0 : (patConsts p).card = 0 := by
    rw [(patConsts_eq_empty_iff p).mpr htf]
    rfl
  refine exact_inclusion_depth_above_alphabet_threshold p hp ?_
  rw [hc0]
  simpa using hcard

/-! ### 2. Sharpness Below Linear Alphabet Size: Universal All-`σ` Non-Morphic Zimin `Z₂` Family -/

/-- Language characterization of `regPatFrom α base n`: for `n ≥ 1`, `L_α(regPatFrom α base n)`
    is the set of all terminal words of length `≥ n`. -/
theorem mem_patLang_regPatFrom_iff {α : Type} (base : Nat) :
    ∀ {n : Nat}, 1 ≤ n → ∀ w : List α,
      w ∈ patLang α (regPatFrom α base n) ↔ n ≤ w.length := by
  intro n hn w
  constructor
  · intro hw
    have hge := mem_patLang_length_ge hw
    simpa [regPatFrom_length] using hge
  · revert base w
    induction n with
    | zero => omega
    | succ m ih =>
        intro base w hlen
        cases m with
        | zero =>
            have hw_ne : w ≠ [] := List.length_pos_iff.mp (by omega)
            refine ⟨{ toFun := fun _ => w, nonempty := fun _ => hw_ne }, ?_⟩
            simp [regPatFrom, evalPat, evalSym]
        | succ m' =>
            cases w with
            | nil => simp at hlen
            | cons c w' =>
                simp only [List.length_cons] at hlen
                rcases ih (by omega) (base + 1) w' (by omega) with ⟨h', hh'⟩
                let h : GroundSubst α :=
                  { toFun := fun x => if x = base then [c] else h'.toFun x
                    nonempty := fun x => by
                      split_ifs
                      · simp
                      · exact h'.nonempty x }
                refine ⟨h, ?_⟩
                have hcongr : evalPat h (regPatFrom α (base + 1) (m' + 1)) =
                    evalPat h' (regPatFrom α (base + 1) (m' + 1)) := by
                  refine evalPat_congr_on_vars (fun x hx => ?_)
                  rw [mem_patVars_regPatFrom] at hx
                  have hne_x : x ≠ base := by omega
                  simp [h, hne_x]
                change h.toFun base ++ evalPat h (regPatFrom α (base + 1) (m' + 1)) = c :: w'
                rw [hcongr,hh']
                simp [h]

/-- Even-indexed elements `[u₀, u₂, u₄, ...]` of a list. -/
def evenSubseq {α : Type} : List α → List α
  | [] => []
  | [a] => [a]
  | a :: _ :: rest => a :: evenSubseq rest

theorem evenSubseq_length_ge {α : Type} :
    ∀ (k : Nat) (u : List α), 2 * k + 1 ≤ u.length → k + 1 ≤ (evenSubseq u).length
  | 0, u, h => by
      cases u with
      | nil => simp at h
      | cons a tail =>
          cases tail with
          | nil => simp [evenSubseq]
          | cons b rest => simp [evenSubseq]
  | k + 1, u, h => by
      cases u with
      | nil => simp at h
      | cons a t1 =>
          cases t1 with
          | nil => simp at h
          | cons b rest =>
              simp only [List.length_cons] at h
              simp only [evenSubseq, List.length_cons]
              have ih := evenSubseq_length_ge k rest (by omega)
              omega

/-- If `a` occurs in `evenSubseq rest`, then `rest = pre ++ [a] ++ suf` with `pre` of even length;
    in particular, in `a :: b :: rest`, `a` and its match in `evenSubseq rest` are separated by
    `b :: pre ≠ []`! -/
theorem mem_evenSubseq_split {α : Type} {a : α} :
    ∀ {u : List α}, a ∈ evenSubseq u → ∃ pre suf : List α, u = pre ++ a :: suf
  | [], h => by simp [evenSubseq] at h
  | [x], h => by
      simp only [evenSubseq, List.mem_singleton] at h
      subst h
      exact ⟨[], [], rfl⟩
  | x :: y :: rest, h => by
      simp only [evenSubseq, List.mem_cons] at h
      rcases h with rfl | htail
      · exact ⟨[], y :: rest, rfl⟩
      · rcases mem_evenSubseq_split htail with ⟨pre, suf, rfl⟩
        exact ⟨x :: y :: pre, suf, rfl⟩

/-- Any list `v` of length `v.length > Fintype.card α` is not `List.Nodup` (Pigeonhole Principle). -/
theorem not_nodup_of_length_gt_card {α : Type} [Fintype α] [DecidableEq α]
    {v : List α} (hlen : Fintype.card α < v.length) : ¬ v.Nodup := by
  intro hnd
  have hle : v.toFinset.card ≤ Fintype.card α := Finset.card_le_univ _
  rw [List.toFinset_card_of_nodup hnd] at hle
  omega

/-- **Non-Adjacent Equal-Letter Pigeonhole Lemma**:
    Over any finite alphabet `α` of cardinality `σ = Fintype.card α`, every word `u : List α`
    of length `2σ + 1 ≤ u.length` splits as `u = l ++ [a] ++ m ++ [a] ++ r` with `m ≠ []`. -/
theorem exists_nonadjacent_repeat {α : Type} [Fintype α] [DecidableEq α]
    {u : List α} (hlen : 2 * Fintype.card α + 1 ≤ u.length) :
    ∃ (a : α) (l m r : List α), m ≠ [] ∧ u = l ++ [a] ++ m ++ [a] ++ r := by
  have hev_len : Fintype.card α + 1 ≤ (evenSubseq u).length :=
    evenSubseq_length_ge (Fintype.card α) u hlen
  have hnot_nd : ¬ (evenSubseq u).Nodup := not_nodup_of_length_gt_card (by omega)
  -- Fuel induction on `w.length` to locate the first duplicate in `evenSubseq w`!
  have hfind : ∀ (fuel : Nat) (w : List α), w.length ≤ fuel → ¬ (evenSubseq w).Nodup →
      ∃ (a : α) (l m r : List α), m ≠ [] ∧ w = l ++ [a] ++ m ++ [a] ++ r := by
    intro fuel
    induction fuel with
    | zero =>
        intro w hw h
        have hnil : w = [] := List.length_eq_zero_iff.mp (by omega)
        subst hnil; exact absurd List.nodup_nil h
    | succ f' ih =>
        intro w hw h
        cases w with
        | nil => exact absurd List.nodup_nil h
        | cons x t1 =>
            cases t1 with
            | nil => exact absurd (List.nodup_singleton x) h
            | cons y rest =>
                simp only [evenSubseq, List.nodup_cons, not_and_or, Decidable.not_not] at h
                rcases h with hmem | hnot_rest
                · rcases mem_evenSubseq_split hmem with ⟨pre, suf, rfl⟩
                  refine ⟨x, [], y :: pre, suf, List.cons_ne_nil y pre, ?_⟩
                  simp [List.append_assoc]
                · simp only [List.length_cons] at hw
                  rcases ih rest (by omega) hnot_rest with ⟨a, l, m, r, hm, hrest⟩
                  refine ⟨a, x :: y :: l, m, r, hm, ?_⟩
                  rw [hrest]
                  simp [List.append_assoc]
  exact hfind u.length u (le_refl _) hnot_nd

/-- The bordered Zimin `Z₂` pattern `q_Z2 = y₁ u₁ u₂ u₁ y₂` (`[var 0, var 1, var 2, var 1, var 3]`). -/
def zimin2BorderedPat (α : Type) : List (Sym α) :=
  [Sym.var 0, Sym.var 1, Sym.var 2, Sym.var 1, Sym.var 3]

theorem luoMeasure_zimin2BorderedPat (α : Type) :
    luoMeasure (zimin2BorderedPat α) = 6 := by
  change 2 * 5 - (insert 0 (insert 1 (insert 2 (insert 1 (insert 3 (∅:Finset Nat)))))).card = 6
  decide

theorem nodup_regPatFrom (α : Type) (base n : Nat) :
    (regPatFrom α base n).Nodup := by
  induction n generalizing base with
  | zero => exact List.nodup_nil
  | succ n ih =>
      simp only [regPatFrom, List.nodup_cons]
      refine ⟨?_, ih (base + 1)⟩
      intro hmem
      have h1 := (mem_patVars_regPatFrom α (base + 1) n base).mp
        ((mem_patVars_iff base _).mpr hmem)
      omega

/-- **Theorem N2 (Part 2a — Universal Non-Morphic Zimin `Z₂` Strict Inclusion for All `σ = |α| ≥ 2`)**:
    For every finite alphabet `α` with `2 ≤ Fintype.card α`, setting `σ = Fintype.card α` and
    `p_σ = regPatFrom α 0 (2σ + 3)`:
    1. `L_α(p_σ) ⊂ L_α(zimin2BorderedPat α)` strictly;
    2. `¬ IsMorphic (zimin2BorderedPat α) p_σ` (genuinely non-morphic!);
    3. `luoMeasure (zimin2BorderedPat α) = 6 < 2σ + 3 = luoMeasure p_σ`. -/
theorem zimin2_universal_nonmorphic_strict_inclusion {α : Type} [Fintype α] [DecidableEq α]
    (hcard : 2 ≤ Fintype.card α) :
    let σ := Fintype.card α
    let p_σ := regPatFrom α 0 (2 * σ + 3)
    let q_Z2 := zimin2BorderedPat α
    patLang α p_σ ⊂ patLang α q_Z2 ∧
    ¬ IsMorphic q_Z2 p_σ ∧
    luoMeasure q_Z2 < luoMeasure p_σ := by
  dsimp only
  let σ := Fintype.card α
  rcases (Finset.card_pos.mp (by rw [Finset.card_univ]; omega : 0 < (Finset.univ : Finset α).card))
    with ⟨a0, _⟩
  refine ⟨⟨?_, ?_⟩, ?_, ?_⟩
  · -- Inclusion: any word `w` of length `≥ 2σ + 3` splits as `c_first :: mid_w ++ [c_last]`
    -- with `mid_w.length ≥ 2σ + 1`, so `mid_w = l ++ [a] ++ m ++ [a] ++ r` (`m ≠ []`)!
    intro w hw
    have hlen : 2 * σ + 3 ≤ w.length :=
      (mem_patLang_regPatFrom_iff 0 (by omega) w).mp hw
    cases w with
    | nil => simp at hlen
    | cons c_first w1 =>
        have hw1_pos : 1 ≤ w1.length := by simp at hlen; omega
        have hw1_ne : w1 ≠ [] := List.length_pos_iff.mp hw1_pos
        let mid_w := w1.dropLast
        let c_last := w1.getLast hw1_ne
        have hw1_split : w1 = mid_w ++ [c_last] := (List.dropLast_append_getLast hw1_ne).symm
        have hmid_len : 2 * σ + 1 ≤ mid_w.length := by
          have hl : w1.length = mid_w.length + 1 := by
            rw [hw1_split, List.length_append, List.length_singleton]
          simp only [List.length_cons] at hlen
          omega
        rcases exists_nonadjacent_repeat hmid_len with ⟨a, l, m, r, hm_ne, hmid_eq⟩
        let h : GroundSubst α :=
          { toFun := fun idx =>
              if idx = 0 then c_first :: l
              else if idx = 1 then [a]
              else if idx = 2 then m
              else r ++ [c_last]
            nonempty := fun idx => by
              split_ifs
              · simp
              · simp
              · exact hm_ne
              · simp }
        refine ⟨h, ?_⟩
        simp only [zimin2BorderedPat, evalPat, evalSym, h, ↓reduceIte,
          Nat.succ_ne_zero, OfNat.ofNat_ne_zero, OfNat.ofNat_ne_one,
          (by decide : (2 : Nat) ≠ 1), (by decide : (3 : Nat) ≠ 0),
          (by decide : (3 : Nat) ≠ 1), (by decide : (3 : Nat) ≠ 2)]
        rw [hw1_split, hmid_eq]
        simp [List.append_assoc]
  · -- Strictness: `[a0, a0, a0, a0, a0]` has length `5 < 2σ + 3` (`σ ≥ 2 ⇒ 2σ + 3 ≥ 7`)
    intro hrev
    let h0 := unitSubst (fun _ => a0)
    have hmem_q : evalPat h0 (zimin2BorderedPat α) ∈ patLang α (zimin2BorderedPat α) := ⟨h0, rfl⟩
    have hmem_p := hrev hmem_q
    have hge := mem_patLang_length_ge hmem_p
    rw [evalPat_unitSubst, List.length_map, regPatFrom_length] at hge
    dsimp [zimin2BorderedPat] at hge
    omega
  · -- Non-morphic: `applyMorph φ q_Z2` contains `(φ.toFun 1)` twice, violating `Nodup (regPatFrom ...)`!
    rintro ⟨φ, hφ⟩
    have hnd : (applyMorph φ (zimin2BorderedPat α)).Nodup := by
      rw [hφ]; exact nodup_regPatFrom α 0 (2 * σ + 3)
    cases hu1 : φ.toFun 1 with
    | nil => exact φ.nonempty 1 hu1
    | cons s1 rest1 =>
        dsimp [zimin2BorderedPat, applyMorph, applyMorphSym] at hnd
        rw [hu1] at hnd
        -- `s1` occurs in the first copy of `s1 :: rest1` AND in the second copy of `s1 :: rest1`!
        have hnot_dup : ∀ (A B C : List (Sym α)) (s : Sym α),
            ¬ (A ++ (s :: B) ++ C).Nodup ∨ s ∉ C := by
          intro A B C s
          by_cases hsC : s ∈ C
          · left
            intro hnd_all
            induction A with
            | nil =>
                simp only [List.nil_append, List.cons_append, List.nodup_cons, List.mem_append] at hnd_all
                exact hnd_all.1 (Or.inr hsC)
            | cons a A' iha =>
                simp only [List.cons_append, List.nodup_cons] at hnd_all
                exact iha hnd_all.2
          · exact Or.inr hsC
        let A := φ.toFun 0
        let B := rest1
        let C := φ.toFun 2 ++ (s1 :: rest1) ++ φ.toFun 3
        have hsC : s1 ∈ C := by
          dsimp [C]; simp
        have hshape : φ.toFun 0 ++ ((s1 :: rest1) ++ (φ.toFun 2 ++ ((s1 :: rest1) ++ (φ.toFun 3 ++ [])))) =
            A ++ (s1 :: B) ++ C := by
          dsimp [A, B, C]; simp [List.append_assoc]
        rw [hshape] at hnd
        rcases hnot_dup A B C s1 with hbad | hnotC
        · exact hbad hnd
        · exact hnotC hsC
  · -- Strict Luo measure inequality: `6 < 2σ + 3` for `σ ≥ 2`
    rw [luoMeasure_zimin2BorderedPat]
    unfold luoMeasure
    rw [regPatFrom_length, patVars_regPatFrom_card]
    omega

/-- Double-run list `[a₁, a₁, a₂, a₂, ...]` built from a list of symbols. -/
def doubleEach {α : Type} : List α → List α
  | [] => []
  | a :: rest => a :: a :: doubleEach rest

@[simp] theorem doubleEach_length {α : Type} (xs : List α) :
    (doubleEach xs).length = 2 * xs.length := by
  induction xs with
  | nil => rfl
  | cons a rest ih => simp [doubleEach, ih]; omega

theorem mem_doubleEach_iff {α : Type} (c : α) (xs : List α) :
    c ∈ doubleEach xs ↔ c ∈ xs := by
  induction xs with
  | nil => simp [doubleEach]
  | cons a rest ih => simp [doubleEach, ih, or_assoc]

/-- In `doubleEach xs` with `xs.Nodup`, NO non-empty word `u` can appear twice with a non-empty
    separator `m` (`doubleEach xs = l ++ u ++ m ++ u ++ r` with `u ≠ []` and `m ≠ []` is impossible!). -/
theorem doubleEach_avoids_nonadjacent_repeat {α : Type} {xs : List α} (hnd : xs.Nodup) :
    ∀ (l u m r : List α), u ≠ [] → m ≠ [] → doubleEach xs ≠ l ++ u ++ m ++ u ++ r := by
  classical
  have noLetters : ∀ (ys : List α), ys.Nodup → ∀ (l : List α) (c : α) (d : α) (mid r : List α),
      doubleEach ys ≠ l ++ c :: d :: (mid ++ c :: r) := by
    intro ys
    induction ys with
    | nil =>
      intro _ l c d mid r he
      have hlen := congrArg List.length he
      simp [doubleEach] at hlen <;> omega
    | cons a ys ih =>
      intro hnd l c d mid r he
      have ha : a ∉ doubleEach ys := fun h => (List.nodup_cons.mp hnd).1 ((mem_doubleEach_iff a ys).mp h)
      cases l with
      | nil =>
        change a :: a :: doubleEach ys = c :: d :: (mid ++ c :: r) at he
        have hc := (List.cons.inj he).1
        have ht := (List.cons.inj (List.cons.inj he).2).2
        apply ha
        rw [ht,hc]
        simp
      | cons b bs =>
        cases bs with
        | nil =>
          change a :: a :: doubleEach ys = b :: c :: d :: (mid ++ c :: r) at he
          have h' := (List.cons.inj he).2
          have hc := (List.cons.inj h').1
          have ht := (List.cons.inj h').2
          apply ha
          rw [ht,hc]
          simp
        | cons e es =>
          change a :: a :: doubleEach ys = b :: e :: (es ++ c :: d :: (mid ++ c :: r)) at he
          exact ih (List.nodup_cons.mp hnd).2 es c d mid r (List.cons.inj (List.cons.inj he).2).2
  intro l u m r hu hm he
  cases u with
  | nil => exact hu rfl
  | cons c ut =>
    cases hh : ut ++ m with
    | nil => exact hm ((List.append_eq_nil_iff.mp hh).2)
    | cons d mid =>
      apply noLetters xs hnd l c d mid (ut ++ r)
      calc
        doubleEach xs = l ++ c :: ((ut ++ m) ++ c :: (ut ++ r)) := by simpa [List.append_assoc] using he
        _ = _ := by rw [hh]; rfl

/-- **Theorem N2 (Part 2b — Exactness of `2σ + 3` Zimin `Z₂` Threshold for All Finite `|α| = σ ≥ 2`)**:
    At length `2σ + 2` (one symbol shorter than `2σ + 3`), `L_α(regPatFrom α 0 (2σ + 2))` is
    **not** contained in `L_α(zimin2BorderedPat α)`. -/
theorem zimin2_threshold_tight_at_2sigma_add_2 {α : Type} [Fintype α] [DecidableEq α]
    (hcard : 2 ≤ Fintype.card α) :
    let σ := Fintype.card α
    ¬ (patLang α (regPatFrom α 0 (2 * σ + 2)) ⊆ patLang α (zimin2BorderedPat α)) := by
  dsimp only
  let xs := (Finset.univ : Finset α).toList
  have hxs_nd : xs.Nodup := Finset.nodup_toList _
  have hxs_len : xs.length = Fintype.card α := by
    rw [Finset.length_toList, Finset.card_univ]
  rcases (Finset.card_pos.mp (by rw [Finset.card_univ]; omega : 0 < (Finset.univ : Finset α).card))
    with ⟨b0, _⟩
  let w_avoid : List α := [b0] ++ doubleEach xs ++ [b0]
  have hw_len : w_avoid.length = 2 * Fintype.card α + 2 := by
    dsimp [w_avoid]; simp [hxs_len] <;> omega
  intro hsub
  have hw_in_p : w_avoid ∈ patLang α (regPatFrom α 0 (2 * Fintype.card α + 2)) := by
    rw [mem_patLang_regPatFrom_iff 0 (by omega)]
    omega
  rcases hsub hw_in_p with ⟨h, hh⟩
  dsimp [zimin2BorderedPat, evalPat, evalSym] at hh
  -- Strip the first character (`b0`) and last character (`b0`) from `hh`:
  -- `h 0` is non-empty (`c0 :: l`), and `h 3` is non-empty (`r ++ [cl]`),
  -- so `doubleEach xs = l ++ h 1 ++ h 2 ++ h 1 ++ r`!
  cases hh0 : h.toFun 0 with
  | nil => exact h.nonempty 0 hh0
  | cons c0 l =>
      have hh3_ne : h.toFun 3 ≠ [] := h.nonempty 3
      let r := (h.toFun 3).dropLast
      let cl := (h.toFun 3).getLast hh3_ne
      have hh3 : h.toFun 3 = r ++ [cl] := (List.dropLast_append_getLast hh3_ne).symm
      rw [hh0, hh3] at hh
      dsimp [w_avoid] at hh
      have hcons : c0 :: (l ++ h.toFun 1 ++ h.toFun 2 ++ h.toFun 1 ++ r ++ [cl]) =
          b0 :: (doubleEach xs ++ [b0]) := by
        simpa [List.append_assoc] using hh
      simp only [List.cons.injEq] at hcons
      have happ_inj : ∀ {β : Type} (l₁ l₂ : List β) (x y : β),
          l₁ ++ [x] = l₂ ++ [y] → l₁ = l₂ := by
        intro β l₁
        induction l₁ with
        | nil =>
            intro l₂ x y h
            cases l₂ with
            | nil => rfl
            | cons a t => have hl := congrArg List.length h; simp at hl <;> omega
        | cons a t₁ ihl =>
            intro l₂ x y h
            cases l₂ with
            | nil => have hl := congrArg List.length h; simp at hl <;> omega
            | cons b t₂ =>
                simp only [List.cons_append, List.cons.injEq] at h
                rw [h.1, ihl t₂ x y h.2]
      have hmid : l ++ h.toFun 1 ++ h.toFun 2 ++ h.toFun 1 ++ r = doubleEach xs :=
        happ_inj _ _ cl b0 hcons.2
      exact doubleEach_avoids_nonadjacent_repeat hxs_nd l (h.toFun 1) (h.toFun 2) r
        (h.nonempty 1) (h.nonempty 2) hmid.symm

/-! ### 3. Binary Non-Morphic Case-Split Strict Inclusion (`L_Bool(z₀ z₁ 0 1 z₂) ⊂ L_Bool(x y₁ x y₂)`) -/

/-- Binary case-split pattern `p_cs = z₀ z₁ false true z₂` (length 5, `#var = 3`, `μ = 7`). -/
def binaryCaseSplitSub : List (Sym Bool) :=
  [Sym.var 0, Sym.var 1, Sym.const false, Sym.const true, Sym.var 2]

/-- Binary single-repeat target `q_cs = x y₁ x y₂` (length 4, `#var = 3`, `μ = 5`). -/
def binaryCaseSplitSup : List (Sym Bool) :=
  [Sym.var 0, Sym.var 1, Sym.var 0, Sym.var 2]

/-- Explicit 5-symbol binary case-split non-morphic strict inclusion:
    `L_Bool(z₀ z₁ 0 1 z₂) ⊂ L_Bool(x y₁ x y₂)` holds across all string lengths, admits NO pattern
    morphism `φ(q_cs) = p_cs`, and obeys `luoMeasure q_cs = 5 < 7 = luoMeasure p_cs`. -/
theorem binary_casesplit_nonmorphic_strict_inclusion :
    patLang Bool binaryCaseSplitSub ⊂ patLang Bool binaryCaseSplitSup ∧
    ¬ IsMorphic binaryCaseSplitSup binaryCaseSplitSub ∧
    luoMeasure binaryCaseSplitSup < luoMeasure binaryCaseSplitSub := by
  refine ⟨⟨?_, ?_⟩, ?_, by decide⟩
  · rintro w ⟨h, rfl⟩
    cases hh0 : h.toFun 0 with
    | nil => exact absurd hh0 (h.nonempty 0)
    | cons b u =>
        cases b with
        | false =>
            -- `false :: u ++ h 1 ++ [false] ++ [true] ++ h 2`: `x = [false]`, `y₁ = u ++ h 1`, `y₂ = true :: h 2`
            let g : GroundSubst Bool :=
              { toFun := fun idx =>
                  if idx = 0 then [false]
                  else if idx = 1 then u ++ h.toFun 1
                  else true :: h.toFun 2
                nonempty := fun idx => by
                  split_ifs
                  · simp
                  · intro hnil
                    exact h.nonempty 1 (List.append_eq_nil_iff.mp hnil).2
                  · simp }
            refine ⟨g, ?_⟩
            dsimp [binaryCaseSplitSup, binaryCaseSplitSub, evalPat, evalSym, g]
            rw [hh0]; simp [List.append_assoc]
        | true =>
            -- `true :: u ++ h 1 ++ [false] ++ [true] ++ h 2`: `x = [true]`, `y₁ = u ++ h 1 ++ [false]`, `y₂ = h 2`
            let g : GroundSubst Bool :=
              { toFun := fun idx =>
                  if idx = 0 then [true]
                  else if idx = 1 then u ++ h.toFun 1 ++ [false]
                  else h.toFun 2
                nonempty := fun idx => by
                  split_ifs
                  · simp
                  · simp
                  · exact h.nonempty 2 }
            refine ⟨g, ?_⟩
            dsimp [binaryCaseSplitSup, binaryCaseSplitSub, evalPat, evalSym, g]
            rw [hh0]; simp [List.append_assoc]
  · -- Strictness: `[false, false, false, false]` has length `4 < 5`
    intro hrev
    have h4 : [false, false, false, false] ∈ patLang Bool binaryCaseSplitSup :=
      ⟨unitSubst (fun _ => false), rfl⟩
    have hge := mem_patLang_length_ge (hrev h4)
    dsimp [binaryCaseSplitSub] at hge
    omega
  · -- Non-morphic: if `applyMorph φ [var 0, var 1, var 0, var 2] = [var 0, var 1, const false, const true, var 2]`,
    -- then `(φ.toFun 0).head` must equal `Sym.var 0` (at index 0), hence `Sym.var 0` would appear at least TWICE
    -- in `binaryCaseSplitSub` (where `Sym.var 0` appears only ONCE)!
    rintro ⟨φ, hφ⟩
    cases hφ0 : φ.toFun 0 with
    | nil => exact φ.nonempty 0 hφ0
    | cons s0 r0 =>
        dsimp [binaryCaseSplitSup, binaryCaseSplitSub, applyMorph, applyMorphSym] at hφ
        rw [hφ0] at hφ
        simp only [List.cons_append, List.cons.injEq] at hφ
        rcases hφ with ⟨rfl, htail⟩
        have hmem : Sym.var 0 ∈ [Sym.var 1, Sym.const false, Sym.const true, Sym.var 2] := by
          rw [← htail]; simp
        simp at hmem


end PatlangInclusionDepth
