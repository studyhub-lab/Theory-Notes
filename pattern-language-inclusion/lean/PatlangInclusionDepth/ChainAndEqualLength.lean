import PatlangInclusionDepth.Defs
namespace PatlangInclusionDepth


/-! ### 1. 1-Uniform Extraction and Equal-Length Strict Monotonicity (`Δ = 0`) -/

/-- Any ground substitution `h` realizing `|evalPat h q| = |q|` agrees on `q` with a 1-uniform
    map `g : Nat → α` (`evalPat h q = q.map (evalUnitSym g)`). -/
theorem exists_unit_eval_of_eq_length {α : Type} (a0 : α) (h : GroundSubst α) (q : List (Sym α))
    (hlen : (evalPat h q).length = q.length) :
    ∃ g : Nat → α, evalPat h q = q.map (evalUnitSym g) := by
  have h1 := (evalPat_length_eq_iff h q).mp hlen
  let g : Nat → α := fun x => (h.toFun x).headD a0
  refine ⟨g, ?_⟩
  have hsing : ∀ x ∈ patVars q, h.toFun x = [g x] := by
    intro x hx
    have hl1 : (h.toFun x).length = 1 := h1 x hx
    cases hfx : h.toFun x with
    | nil => rw [hfx] at hl1; simp at hl1
    | cons b tail =>
        rw [hfx] at hl1
        have htail : tail = [] := List.length_eq_zero_iff.mp (by have hh : tail.length + 1 = 1 := hl1; omega)
        subst htail
        simp [g, hfx]
  rw [← evalPat_unitSubst g q]
  exact evalPat_congr_on_vars hsing

/-- Pointwise discriminating lemma over an alphabet with `a0 ≠ a1`: if `∀ f, evalUnitSym f s₁ = evalUnitSym f s₂`,
    then `s₁ = s₂`. -/
theorem sym_eq_of_forall_evalUnitSym {α : Type} [DecidableEq α] {a0 a1 : α} (hne : a0 ≠ a1)
    {s₁ s₂ : Sym α} (h : ∀ f : Nat → α, evalUnitSym f s₁ = evalUnitSym f s₂) :
    s₁ = s₂ := by
  cases s₁ with
  | const c₁ =>
      cases s₂ with
      | const c₂ =>
          have h0 := h (fun _ => a0)
          simp [evalUnitSym] at h0
          rw [h0]
      | var z₂ =>
          let b : α := if c₁ = a0 then a1 else a0
          have hb_ne : c₁ ≠ b := by
            dsimp [b]; split_ifs with hc
            · rw [hc]; exact hne
            · exact hc
          have h0 := h (fun _ => b)
          simp [evalUnitSym] at h0
          exact absurd h0 hb_ne
  | var z₁ =>
      cases s₂ with
      | const c₂ =>
          let b : α := if c₂ = a0 then a1 else a0
          have hb_ne : b ≠ c₂ := by
            dsimp [b]; split_ifs with hc
            · rw [hc]; exact hne.symm
            · exact fun h' => hc h'.symm
          have h0 := h (fun _ => b)
          simp [evalUnitSym] at h0
          exact absurd h0 hb_ne
      | var z₂ =>
          by_contra hzne
          have hzne' : z₁ ≠ z₂ := fun heq => hzne (by rw [heq])
          have h0 := h (fun u => if u = z₁ then a0 else a1)
          simp [evalUnitSym, Ne.symm hzne'] at h0
          exact hne h0

/-- Lookup value paired with `Sym.var y` in `List.zip q p`, defaulting to `Sym.var y`. -/
def lookupVarTarget {α : Type} (y : Nat) : List (Sym α) → List (Sym α) → Sym α
  | Sym.var x :: q', sp :: p' =>
      if x = y then sp else lookupVarTarget y q' p'
  | Sym.const _ :: q', _ :: p' => lookupVarTarget y q' p'
  | _, _ => Sym.var y

/-- 1-uniform symbol map induced by `φ_var : Nat → Sym α`. -/
def mapUnitMorph {α : Type} (φ_var : Nat → Sym α) : Sym α → Sym α
  | Sym.const c => Sym.const c
  | Sym.var y   => φ_var y

/-- Helper extracting pointwise `g y = evalUnitSym f sp` from aligned list equality. -/
private theorem aligned_eval_at_index {α : Type} {q p : List (Sym α)} {g f : Nat → α}
    (heq : q.map (evalUnitSym g) = p.map (evalUnitSym f)) :
    ∀ {sq sp : Sym α}, (sq, sp) ∈ List.zip q p → evalUnitSym g sq = evalUnitSym f sp := by
  induction q generalizing p with
  | nil => simp
  | cons sq0 q' ih =>
      cases p with
      | nil => simp
      | cons sp0 p' =>
          simp only [List.map_cons, List.cons.injEq] at heq
          intro sq sp hmem
          simp only [List.zip_cons_cons, List.mem_cons, Prod.mk.injEq] at hmem
          rcases hmem with ⟨rfl, rfl⟩ | htail
          · exact heq.1
          · exact ih heq.2 htail

/-- **Shinohara's Equal-Length 1-Uniform Morphism Extraction (`|p| = |q|` & `L(p) ⊆ L(q)`)**:
    When `a0 ≠ a1`, `|p| = |q|` and `L_α(p) ⊆ L_α(q)` imply `p = q.map (mapUnitMorph φ_var)`. -/
theorem equal_length_unit_morphism {α : Type} [DecidableEq α] {a0 a1 : α} (hne : a0 ≠ a1)
    {p q : List (Sym α)} (hlen : p.length = q.length)
    (hsub : patLang α p ⊆ patLang α q) :
    ∃ φ_var : Nat → Sym α, q.map (mapUnitMorph φ_var) = p := by
  have hall : ∀ f : Nat → α, ∃ g : Nat → α, q.map (evalUnitSym g) = p.map (evalUnitSym f) := by
    intro f
    have hmem : evalPat (unitSubst f) p ∈ patLang α q := hsub ⟨unitSubst f, rfl⟩
    rcases hmem with ⟨h, hh⟩
    have hlen_h : (evalPat h q).length = q.length := by
      rw [hh, evalPat_unitSubst, List.length_map, hlen]
    rcases exists_unit_eval_of_eq_length a0 h q hlen_h with ⟨g, hg⟩
    refine ⟨g, ?_⟩
    rw [← hg, hh, evalPat_unitSubst]
  -- Every aligned `(Sym.const c, sp) ∈ zip q p` satisfies `sp = Sym.const c`
  have hconst_align : ∀ {c : α} {sp : Sym α}, (Sym.const c, sp) ∈ List.zip q p → sp = Sym.const c := by
    intro c sp hzip
    have hpt : ∀ f : Nat → α, evalUnitSym f (Sym.const c) = evalUnitSym f sp := by
      intro f
      rcases hall f with ⟨g, hg⟩
      have h1 := aligned_eval_at_index hg hzip
      simpa [evalUnitSym] using h1
    exact (sym_eq_of_forall_evalUnitSym hne hpt).symm
  -- Any two aligned pairs `(Sym.var y, s₁)` and `(Sym.var y, s₂)` in `zip q p` satisfy `s₁ = s₂`
  have hvar_unique : ∀ {y : Nat} {s₁ s₂ : Sym α},
      (Sym.var y, s₁) ∈ List.zip q p → (Sym.var y, s₂) ∈ List.zip q p → s₁ = s₂ := by
    intro y s₁ s₂ hz1 hz2
    refine sym_eq_of_forall_evalUnitSym hne (fun f => ?_)
    rcases hall f with ⟨g, hg⟩
    have e1 := aligned_eval_at_index hg hz1
    have e2 := aligned_eval_at_index hg hz2
    simp only [evalUnitSym] at e1 e2
    exact e1.symm.trans e2
  let φ_var : Nat → Sym α := fun y => lookupVarTarget y q p
  -- First show that if `(Sym.var y, sp) ∈ zip q p`, then `lookupVarTarget y q p = sp`
  have hlookup : ∀ (q₀ p₀ : List (Sym α)),
      (∀ {y : Nat} {s₁ s₂ : Sym α},
        (Sym.var y, s₁) ∈ List.zip q₀ p₀ → (Sym.var y, s₂) ∈ List.zip q₀ p₀ → s₁ = s₂) →
      ∀ {y : Nat} {sp : Sym α}, (Sym.var y, sp) ∈ List.zip q₀ p₀ →
        lookupVarTarget y q₀ p₀ = sp := by
    intro q₀
    induction q₀ with
    | nil => simp
    | cons sq q' ih =>
        intro p₀ huniq y sp hmem
        cases p₀ with
        | nil => simp at hmem
        | cons sp0 p' =>
            simp only [List.zip_cons_cons, List.mem_cons, Prod.mk.injEq] at hmem
            cases sq with
            | const c =>
                rcases hmem with ⟨hbad, _⟩ | htail
                · cases hbad
                · simp only [lookupVarTarget]
                  exact ih p' (fun hz1 hz2 => huniq (List.Mem.tail _ hz1) (List.Mem.tail _ hz2)) htail
            | var x =>
                simp only [lookupVarTarget]
                by_cases hxy : x = y
                · subst hxy
                  simp only [ ↓reduceIte]
                  rcases hmem with ⟨_, rfl⟩ | htail
                  · rfl
                  · exact huniq (List.Mem.head _) (List.Mem.tail _ htail)
                · simp only [hxy, ↓reduceIte]
                  rcases hmem with ⟨hbad, _⟩ | htail
                  · cases hbad; exact absurd rfl hxy
                  · exact ih p' (fun hz1 hz2 => huniq (List.Mem.tail _ hz1) (List.Mem.tail _ hz2)) htail
  -- Now verify `q.map (mapUnitMorph φ_var) = p` across any suffix `(q₁, p₁)` of `(q, p)`
  have hmap_sub : ∀ (q₁ p₁ : List (Sym α)),
      q₁.length = p₁.length →
      (∀ pair ∈ List.zip q₁ p₁, pair ∈ List.zip q p) →
      q₁.map (mapUnitMorph φ_var) = p₁ := by
    intro q₁
    induction q₁ with
    | nil =>
        intro p₁ hl _
        symm
        exact List.length_eq_zero_iff.mp hl.symm
    | cons sq q' ih =>
        intro p₁ hl hsub_zip
        cases p₁ with
        | nil => simp at hl
        | cons sp p' =>
            simp only [List.length_cons] at hl
            have hhead_mem : (sq, sp) ∈ List.zip q p :=
              hsub_zip (sq, sp) (List.Mem.head _)
            have htail_eq : q'.map (mapUnitMorph φ_var) = p' :=
              ih p' (by omega) (fun pair hp => hsub_zip pair (List.Mem.tail _ hp))
            simp only [List.map_cons, htail_eq, List.cons.injEq, and_true]
            cases sq with
            | const c =>
                simp only [mapUnitMorph]
                exact (hconst_align hhead_mem).symm
            | var y =>
                simp only [mapUnitMorph, φ_var]
                exact hlookup q p hvar_unique hhead_mem
  exact ⟨φ_var, hmap_sub q p hlen.symm (fun _ hm => hm)⟩

/-- Helper: variables of `q.map (mapUnitMorph φ_var)` lie inside `(patVars q).biUnion (fun y => patVars [φ_var y])`. -/
theorem patVars_map_mapUnitMorph_sub {α : Type} (φ_var : Nat → Sym α) (q : List (Sym α)) :
    patVars (q.map (mapUnitMorph φ_var)) ⊆
      (patVars q).biUnion (fun y => patVars [φ_var y]) := by
  induction q with
  | nil => simp
  | cons s rest ih =>
      cases s with
      | const c =>
          simp only [List.map_cons, mapUnitMorph, patVars_const]
          exact ih
      | var y =>
          simp only [List.map_cons, mapUnitMorph, patVars_var]
          intro z hz
          have hz' : z ∈ patVars ([φ_var y] ++ rest.map (mapUnitMorph φ_var)) := by
            simpa using hz
          rw [patVars_append, Finset.mem_union] at hz'
          rw [Finset.mem_biUnion]
          rcases hz' with h1 | h2
          · exact ⟨y, Finset.mem_insert_self y _, h1⟩
          · rcases Finset.mem_biUnion.mp (ih h2) with ⟨y', hy', hzy'⟩
            exact ⟨y', Finset.mem_insert_of_mem hy', hzy'⟩

theorem patVars_singleton_card_le_one {α : Type} (s : Sym α) :
    (patVars [s]).card ≤ 1 := by
  cases s <;> simp [patVars]

/-- Under a 1-uniform pattern morphism `p = q.map (mapUnitMorph φ_var)`, `#var(p) ≤ #var(q)`,
    and equality `#var(p) = #var(q)` implies `L_α(q) ⊆ L_α(p)` (via an explicit inverse renaming!). -/
theorem card_patVars_le_and_inv_of_unit_morph {α : Type} (φ_var : Nat → Sym α) (q : List (Sym α)) :
    (patVars (q.map (mapUnitMorph φ_var))).card ≤ (patVars q).card ∧
    ((patVars (q.map (mapUnitMorph φ_var))).card = (patVars q).card →
      IsMorphic (q.map (mapUnitMorph φ_var)) q) := by
  let p := q.map (mapUnitMorph φ_var)
  have hsub := patVars_map_mapUnitMorph_sub φ_var q
  have hcard_ub1 : (patVars p).card ≤ ((patVars q).biUnion (fun y => patVars [φ_var y])).card :=
    Finset.card_le_card hsub
  have hcard_ub2 : ((patVars q).biUnion (fun y => patVars [φ_var y])).card ≤
      ∑ y ∈ patVars q, (patVars [φ_var y]).card := Finset.card_biUnion_le
  have hcard_ub3 : ∑ y ∈ patVars q, (patVars [φ_var y]).card ≤ ∑ _y ∈ patVars q, 1 :=
    Finset.sum_le_sum (fun y _ => patVars_singleton_card_le_one (φ_var y))
  have hsum1 : (∑ _y ∈ patVars q, 1) = (patVars q).card := by simp
  have hle : (patVars p).card ≤ (patVars q).card := by omega
  refine ⟨hle, fun heq => ?_⟩
  change (patVars p).card = (patVars q).card at heq
  -- When `(patVars p).card = (patVars q).card`, every `y ∈ patVars q` must have `(patVars [φ_var y]).card = 1`
  -- (so `φ_var y = Sym.var (ρ y)`), AND `biUnion` has size `∑ 1`, so distinct `y₁ ≠ y₂ ∈ patVars q`
  -- cannot map to the same `Sym.var z`!
  have hsum_eq : ∑ y ∈ patVars q, (patVars [φ_var y]).card = ∑ _y ∈ patVars q, 1 := by omega
  have hbi_eq : ((patVars q).biUnion (fun y => patVars [φ_var y])).card =
      ∑ y ∈ patVars q, (patVars [φ_var y]).card := by omega
  have hall_one : ∀ y ∈ patVars q, (patVars [φ_var y]).card = 1 := by
    by_contra hnot
    push_neg at hnot
    rcases hnot with ⟨y0, hy0, hne1⟩
    have hlt1 : (patVars [φ_var y0]).card < 1 := by
      have h1 := patVars_singleton_card_le_one (φ_var y0); omega
    have hstrict : ∑ y ∈ patVars q, (patVars [φ_var y]).card < ∑ _y ∈ patVars q, 1 :=
      Finset.sum_lt_sum (fun y _ => patVars_singleton_card_le_one (φ_var y)) ⟨y0, hy0, hlt1⟩
    omega
  -- Extract `ρ : Nat → Nat` such that `φ_var y = Sym.var (ρ y)` for all `y ∈ patVars q`
  let ρ : Nat → Nat := fun y =>
    match φ_var y with
    | Sym.var z => z
    | Sym.const _ => y
  have hρ_spec : ∀ y ∈ patVars q, φ_var y = Sym.var (ρ y) := by
    intro y hy
    have hc1 := hall_one y hy
    cases hφ : φ_var y with
    | const c => rw [hφ] at hc1; simp [patVars] at hc1
    | var z => simp [ρ, hφ]
  -- Prove `ρ` is injective on `patVars q`: if `y₁ ≠ y₂ ∈ patVars q` had `ρ y₁ = ρ y₂`,
  -- then `patVars q` would map into `(patVars q).erase y₂`'s image of size `≤ card - 1`!
  have hρ_inj : ∀ y₁ ∈ patVars q, ∀ y₂ ∈ patVars q, ρ y₁ = ρ y₂ → y₁ = y₂ := by
    intro y₁ hy₁ y₂ hy₂ hρeq
    by_contra hne_y
    have h_sub_erase : (patVars q).biUnion (fun y => patVars [φ_var y]) ⊆
        ((patVars q).erase y₂).biUnion (fun y => patVars [φ_var y]) := by
      intro z hz
      rw [Finset.mem_biUnion] at hz ⊢
      rcases hz with ⟨y, hy, hzy⟩
      by_cases hy2 : y = y₂
      · subst hy2
        refine ⟨y₁, Finset.mem_erase.mpr ⟨hne_y, hy₁⟩, ?_⟩
        rw [hρ_spec y₁ hy₁, hρeq]
        rwa [← hρ_spec y hy]
      · exact ⟨y, Finset.mem_erase.mpr ⟨hy2, hy⟩, hzy⟩
    have hc_le1 : ((patVars q).biUnion (fun y => patVars [φ_var y])).card ≤
        (((patVars q).erase y₂).biUnion (fun y => patVars [φ_var y])).card :=
      Finset.card_le_card h_sub_erase
    have hc_le2 : (((patVars q).erase y₂).biUnion (fun y => patVars [φ_var y])).card ≤
        ∑ y ∈ (patVars q).erase y₂, (patVars [φ_var y]).card := Finset.card_biUnion_le
    have hc_le3 : ∑ y ∈ (patVars q).erase y₂, (patVars [φ_var y]).card ≤
        ∑ _y ∈ (patVars q).erase y₂, 1 :=
      Finset.sum_le_sum (fun y _ => patVars_singleton_card_le_one (φ_var y))
    have herase_card : ((patVars q).erase y₂).card + 1 = (patVars q).card :=
      Finset.card_erase_add_one hy₂
    have hsum_er : (∑ _y ∈ (patVars q).erase y₂, 1) = ((patVars q).erase y₂).card := by simp
    omega
  -- Construct inverse morphism `ψ : PatMorph α` sending `z ↦ [Sym.var y]` whenever `y ∈ patVars q ∧ ρ y = z`
  classical
  let ψ : PatMorph α :=
    { toFun := fun z =>
        if h : ∃ y ∈ patVars q, ρ y = z then [Sym.var (Classical.choose h)]
        else [Sym.var z]
      nonempty := fun z => by
        split_ifs <;> simp }
  refine ⟨ψ, ?_⟩
  have hψ_on_q : ∀ y ∈ patVars q, applyMorphSym ψ (φ_var y) = [Sym.var y] := by
    intro y hy
    rw [hρ_spec y hy]
    simp only [applyMorphSym, ψ]
    have hex : ∃ y' ∈ patVars q, ρ y' = ρ y := ⟨y, hy, rfl⟩
    rw [dif_pos hex]
    have hspec := Classical.choose_spec hex
    have heq_y : Classical.choose hex = y := hρ_inj _ hspec.1 y hy hspec.2
    rw [heq_y]
  -- Induct on any sublist `q₁` with `patVars q₁ ⊆ patVars q`
  have hind : ∀ q₁ : List (Sym α), patVars q₁ ⊆ patVars q →
      applyMorph ψ (q₁.map (mapUnitMorph φ_var)) = q₁ := by
    intro q₁
    induction q₁ with
    | nil => intro _; rfl
    | cons s rest ih =>
        intro hsub1
        cases s with
        | const c =>
            simp only [patVars_const] at hsub1
            simp [mapUnitMorph, applyMorph, applyMorphSym, ih hsub1]
        | var y =>
            simp only [patVars_var] at hsub1
            have hy : y ∈ patVars q := hsub1 (Finset.mem_insert_self y _)
            have hrest : patVars rest ⊆ patVars q :=
              fun u hu => hsub1 (Finset.mem_insert_of_mem hu)
            simp only [List.map_cons, mapUnitMorph, applyMorph, hψ_on_q y hy,
              List.singleton_append, ih hrest]
  exact hind q (fun _ h => h)

/-- **Proposition N1 (Part 2 — Equal-Length Strict Monotonicity, `Δ = 0`)**:
    Over any alphabet `α` with `a0 ≠ a1`, if `|p| = |q|` and `L_α(p) ⊂ L_α(q)`, then
    `#var(p) < #var(q)` and `luoMeasure q < luoMeasure p`. -/
theorem equal_length_strict_monotonicity {α : Type} [DecidableEq α] {a0 a1 : α} (hne : a0 ≠ a1)
    {p q : List (Sym α)} (hlen : p.length = q.length)
    (hstrict : patLang α p ⊂ patLang α q) :
    (patVars p).card < (patVars q).card ∧ luoMeasure q < luoMeasure p := by
  rcases hstrict with ⟨hsub, hnot_rev⟩
  rcases equal_length_unit_morphism hne hlen hsub with ⟨φ_var, hmap⟩
  rcases card_patVars_le_and_inv_of_unit_morph φ_var q with ⟨hle, hinv⟩
  rw [hmap] at hle hinv
  have hlt : (patVars p).card < (patVars q).card := by
    by_contra hge
    have heq : (patVars p).card = (patVars q).card := by omega
    have hrev : patLang α q ⊆ patLang α p := patLang_sub_of_morphic (hinv heq)
    exact hnot_rev hrev
  refine ⟨hlt, ?_⟩
  unfold luoMeasure
  have hpv := patVars_card_le_length p
  have hqv := patVars_card_le_length q
  omega

/-- Corollary for non-strict inclusion at equal length: `|p| = |q|` and `L_α(p) ⊆ L_α(q)`
    imply `#var(p) ≤ #var(q)`. -/
theorem card_patVars_le_of_eq_length_sub {α : Type} [DecidableEq α] {a0 a1 : α} (hne : a0 ≠ a1)
    {p q : List (Sym α)} (hlen : p.length = q.length)
    (hsub : patLang α p ⊆ patLang α q) :
    (patVars p).card ≤ (patVars q).card := by
  rcases equal_length_unit_morphism hne hlen hsub with ⟨φ_var, hmap⟩
  have h := (card_patVars_le_and_inv_of_unit_morph φ_var q).1
  rwa [hmap] at h




/-! ### 2. General Morphic Strict Monotonicity (`IsMorphic q p` & `L_α(p) ⊂ L_α(q)`) -/

/-- Count occurrences of `Sym.var x` in pattern `q`. -/
def varCount {α : Type} (x : Nat) : List (Sym α) → Nat
  | [] => 0
  | Sym.const _ :: rest => varCount x rest
  | Sym.var y :: rest => (if y = x then 1 else 0) + varCount x rest

theorem varCount_pos_of_mem_patVars {α : Type} {x : Nat} {q : List (Sym α)}
    (hx : x ∈ patVars q) : 1 ≤ varCount x q := by
  induction q with
  | nil => simp at hx
  | cons s rest ih =>
      cases s with
      | const _ => simp [varCount]; exact ih hx
      | var y =>
          simp only [patVars_var, Finset.mem_insert] at hx
          simp only [varCount]
          by_cases hyx : y = x
          · simp [hyx]
          · simp only [hyx, ↓reduceIte, zero_add]
            rcases hx with rfl | hrest
            · exact absurd rfl hyx
            · exact ih hrest

theorem applyMorph_length_ge_add_sum {α : Type} (φ : PatMorph α) (q : List (Sym α)) :
    q.length + ∑ x ∈ patVars q, ((φ.toFun x).length - 1) ≤ (applyMorph φ q).length := by
  induction q with
  | nil => simp [applyMorph]
  | cons s rest ih =>
      cases s with
      | const c =>
          simp only [patVars_const, List.length_cons, applyMorph, applyMorphSym,
            List.singleton_append]
          omega
      | var x =>
          simp only [patVars_var, List.length_cons, applyMorph, applyMorphSym,
            List.length_append]
          have hpos : 1 ≤ (φ.toFun x).length := List.length_pos_iff.mpr (φ.nonempty x)
          by_cases hx : x ∈ patVars rest
          · rw [Finset.insert_eq_of_mem hx]
            omega
          · rw [Finset.sum_insert hx]
            omega

theorem patVars_applyMorph_sub {α : Type} (φ : PatMorph α) (q : List (Sym α)) :
    patVars (applyMorph φ q) ⊆ (patVars q).biUnion (fun x => patVars (φ.toFun x)) := by
  induction q with
  | nil => simp [applyMorph]
  | cons s rest ih =>
      cases s with
      | const c =>
          simp only [applyMorph, applyMorphSym, List.singleton_append, patVars_const]
          exact ih
      | var x =>
          simp only [applyMorph, applyMorphSym, patVars_append, patVars_var]
          intro z hz
          rw [Finset.mem_union] at hz
          rw [Finset.mem_biUnion]
          rcases hz with h1 | h2
          · exact ⟨x, Finset.mem_insert_self x _, h1⟩
          · rcases Finset.mem_biUnion.mp (ih h2) with ⟨y, hy, hzy⟩
            exact ⟨y, Finset.mem_insert_of_mem hy, hzy⟩

theorem patVars_applyMorph_card_le {α : Type} (φ : PatMorph α) (q : List (Sym α)) :
    (patVars (applyMorph φ q)).card ≤ (patVars q).card + ∑ x ∈ patVars q, ((φ.toFun x).length - 1) := by
  have h1 : (patVars (applyMorph φ q)).card ≤
      ((patVars q).biUnion (fun x => patVars (φ.toFun x))).card :=
    Finset.card_le_card (patVars_applyMorph_sub φ q)
  have h2 : ((patVars q).biUnion (fun x => patVars (φ.toFun x))).card ≤
      ∑ x ∈ patVars q, (patVars (φ.toFun x)).card := Finset.card_biUnion_le
  have h3 : ∑ x ∈ patVars q, (patVars (φ.toFun x)).card ≤
      ∑ x ∈ patVars q, (1 + ((φ.toFun x).length - 1)) := by
    refine Finset.sum_le_sum (fun x _ => ?_)
    have hlen_pos : 1 ≤ (φ.toFun x).length := List.length_pos_iff.mpr (φ.nonempty x)
    have hvc := patVars_card_le_length (φ.toFun x)
    omega
  rw [Finset.sum_add_distrib] at h3
  have hsum1 : (∑ _x ∈ patVars q, 1) = (patVars q).card := by simp
  omega

theorem applyMorph_length_eq_of_sum_zero {α : Type} (φ : PatMorph α) (q : List (Sym α))
    (hz : ∑ x ∈ patVars q, ((φ.toFun x).length - 1) = 0) :
    (applyMorph φ q).length = q.length := by
  have hall1 : ∀ x ∈ patVars q, (φ.toFun x).length = 1 := by
    intro x hx
    have hpos : 1 ≤ (φ.toFun x).length := List.length_pos_iff.mpr (φ.nonempty x)
    have hle : (φ.toFun x).length - 1 ≤ ∑ y ∈ patVars q, ((φ.toFun y).length - 1) :=
      Finset.single_le_sum (f:=fun y => (φ.toFun y).length - 1) (fun _ _ => Nat.zero_le _) hx
    omega
  clear hz
  induction q with
  | nil => rfl
  | cons s rest ih =>
      cases s with
      | const c =>
          simp only [patVars_const] at hall1
          simp [applyMorph, applyMorphSym, ih hall1]
      | var x =>
          simp only [patVars_var, Finset.mem_insert, forall_eq_or_imp] at hall1
          simp only [applyMorph, applyMorphSym, List.length_append, List.length_cons,
            hall1.1, ih hall1.2]
          omega

/-- **Morphic Strict Monotonicity (Baseline Formalization Matching `patlang-depth`, 2026)**:
    Over any alphabet `α` with `a0 ≠ a1`, if `IsMorphic q p` (`φ(q) = p`) and `L_α(p) ⊂ L_α(q)`,
    then `luoMeasure q < luoMeasure p`. -/
theorem morphic_strict_monotonicity {α : Type} [DecidableEq α] {a0 a1 : α} (hne : a0 ≠ a1)
    {p q : List (Sym α)} (hm : IsMorphic q p) (hstrict : patLang α p ⊂ patLang α q) :
    luoMeasure q < luoMeasure p := by
  rcases hm with ⟨φ, rfl⟩
  let S := ∑ x ∈ patVars q, ((φ.toFun x).length - 1)
  by_cases hS : S = 0
  · have hlen : (applyMorph φ q).length = q.length := applyMorph_length_eq_of_sum_zero φ q hS
    exact (equal_length_strict_monotonicity hne hlen hstrict).2
  · have hlen_lb := applyMorph_length_ge_add_sum φ q
    have hvar_ub := patVars_applyMorph_card_le φ q
    have hqv := patVars_card_le_length q
    have hpv := patVars_card_le_length (applyMorph φ q)
    unfold luoMeasure
    change ∑ x ∈ patVars q, ((φ.toFun x).length - 1) ≠ 0 at hS
    omega




/-! ### 3. Universal Constructive Chain Lower Bound (`ID_α(p) ≥ 2|p| - #var(p) - 1`) -/

/-- Regular terminal-free pattern `[var base, var (base+1), ..., var (base+n-1)]` of length `n`. -/
def regPatFrom (α : Type) (base : Nat) : Nat → List (Sym α)
  | 0 => []
  | n + 1 => Sym.var base :: regPatFrom α (base + 1) n

@[simp] theorem regPatFrom_length (α : Type) (base n : Nat) :
    (regPatFrom α base n).length = n := by
  induction n generalizing base with
  | zero => rfl
  | succ n ih => simp [regPatFrom, ih]

theorem mem_patVars_regPatFrom (α : Type) (base n x : Nat) :
    x ∈ patVars (regPatFrom α base n) ↔ base ≤ x ∧ x < base + n := by
  induction n generalizing base with
  | zero => simp [regPatFrom]
  | succ n ih =>
      simp only [regPatFrom, patVars_var, Finset.mem_insert, ih]
      omega

theorem patVars_regPatFrom_card (α : Type) (base n : Nat) :
    (patVars (regPatFrom α base n)).card = n := by
  induction n generalizing base with
  | zero => rfl
  | succ n ih =>
      simp only [regPatFrom, patVars_var]
      have hnot : base ∉ patVars (regPatFrom α (base + 1) n) := by
        rw [mem_patVars_regPatFrom]; omega
      rw [Finset.card_insert_of_notMem hnot, ih (base + 1)]

/-- Strict length-expansion step: `L_α(regPatFrom α base (n + 2)) ⊂ L_α(regPatFrom α base (n + 1))`. -/
theorem regPatFrom_strict_step {α : Type} (a0 : α) (base n : Nat) :
    patLang α (regPatFrom α base (n + 2)) ⊂ patLang α (regPatFrom α base (n + 1)) := by
  have hm : IsMorphic (regPatFrom α base (n + 1)) (regPatFrom α base (n + 2)) := by
    let lastVar := base + n
    let φ : PatMorph α :=
      { toFun := fun x =>
          if x = lastVar then [Sym.var lastVar, Sym.var (lastVar + 1)]
          else [Sym.var x]
        nonempty := fun x => by split_ifs <;> simp }
    refine ⟨φ, ?_⟩
    have haux : ∀ (b k : Nat), b + k = lastVar →
        applyMorph φ (regPatFrom α b (k + 1)) = regPatFrom α b (k + 2) := by
      intro b k
      induction k generalizing b with
      | zero =>
          intro hbk
          have h : b = lastVar := by simpa using hbk
          simp [regPatFrom, applyMorph, applyMorphSym, φ, h]
      | succ k' ih =>
          intro hbk
          have hne_b : b ≠ lastVar := by omega
          change (if b = lastVar then [Sym.var lastVar, Sym.var (lastVar+1)] else [Sym.var b]) ++ applyMorph φ (regPatFrom α (b+1) (k' + 1)) = Sym.var b :: regPatFrom α (b+1) (k' + 2)
          rw [if_neg hne_b, ih (b + 1) (by omega)]
          rfl
    exact haux base n rfl
  refine ⟨patLang_sub_of_morphic hm, fun hrev => ?_⟩
  have hle := length_le_of_patLang_sub a0 hrev
  simp only [regPatFrom_length] at hle
  omega

/-- Replace variable `u` by a single symbol `target` throughout a pattern. -/
def substSingleVar {α : Type} (u : Nat) (target : Sym α) (r : List (Sym α)) : List (Sym α) :=
  r.map (fun s => match s with
    | Sym.const c => Sym.const c
    | Sym.var x   => if x = u then target else Sym.var x)

@[simp] theorem substSingleVar_length {α : Type} (u : Nat) (target : Sym α) (r : List (Sym α)) :
    (substSingleVar u target r).length = r.length := by
  simp [substSingleVar]

theorem substSingleVar_isMorphic {α : Type} (u : Nat) (target : Sym α) (r : List (Sym α)) :
    IsMorphic r (substSingleVar u target r) := by
  let φ : PatMorph α :=
    { toFun := fun x => if x = u then [target] else [Sym.var x]
      nonempty := fun x => by split_ifs <;> simp }
  refine ⟨φ, ?_⟩
  induction r with
  | nil => rfl
  | cons s rest ih =>
      cases s with
      | const c => simp [substSingleVar, applyMorph, applyMorphSym, ih]
      | var x =>
          dsimp only [substSingleVar, List.map_cons, applyMorph, applyMorphSym, φ]
          split_ifs <;> simp [substSingleVar] at ih ⊢ <;> exact ih

theorem patVars_substSingleVar_const {α : Type} (u : Nat) (c : α) (r : List (Sym α)) :
    patVars (substSingleVar u (Sym.const c) r) = (patVars r).erase u := by
  induction r with
  | nil => simp [substSingleVar]
  | cons s rest ih =>
      cases s with
      | const d => exact ih
      | var x =>
          dsimp only [substSingleVar, List.map_cons]
          by_cases hxu : x = u
          · subst hxu
            simpa [substSingleVar, Finset.erase_insert_eq_erase] using ih
          · simp only [hxu, ↓reduceIte, patVars_var]
            change insert x (patVars (substSingleVar u (Sym.const c) rest)) =
              (insert x (patVars rest)).erase u
            rw [ih, Finset.erase_insert_of_ne hxu]

theorem patVars_substSingleVar_var_of_mem {α : Type} {u v : Nat} {r : List (Sym α)}
    (huv : u ≠ v) (hv : v ∈ patVars r) :
    patVars (substSingleVar u (Sym.var v) r) = (patVars r).erase u := by
  have hsub : ∀ q : List (Sym α),
      patVars (substSingleVar u (Sym.var v) q) =
        if u ∈ patVars q then insert v ((patVars q).erase u) else patVars q := by
    intro q
    induction q with
    | nil => simp [substSingleVar]
    | cons s rest ih =>
        cases s with
        | const _ => exact ih
        | var x =>
            dsimp only [substSingleVar, List.map_cons]
            by_cases hxu : x = u
            · subst hxu
              simp only [↓reduceIte, patVars_var, Finset.mem_insert_self]
              change insert v (patVars (substSingleVar x (Sym.var v) rest)) =
                insert v ((insert x (patVars rest)).erase x)
              rw [ih, Finset.erase_insert_eq_erase]
              split_ifs with hmem
              · rw [Finset.insert_idem]
              · rw [Finset.erase_eq_of_notMem hmem]
            · simp only [hxu, ↓reduceIte, patVars_var]
              change insert x (patVars (substSingleVar u (Sym.var v) rest)) =
                if u ∈ insert x (patVars rest) then insert v ((insert x (patVars rest)).erase u)
                else insert x (patVars rest)
              have hmem_iff : (u ∈ insert x (patVars rest)) ↔ (u ∈ patVars rest) := by
                simp [Ne.symm hxu]
              rw [ih]
              by_cases hm : u ∈ patVars rest
              · have hm' : u ∈ insert x (patVars rest) := Finset.mem_insert_of_mem hm
                rw [if_pos hm, if_pos hm', Finset.erase_insert_of_ne hxu]
                ext z; simp [or_left_comm]
              · have hm' : u ∉ insert x (patVars rest) := by
                  rw [hmem_iff]; exact hm
                rw [if_neg hm, if_neg hm']
  rw [hsub r]
  split_ifs with hu
  · exact Finset.insert_eq_of_mem (Finset.mem_erase.mpr ⟨huv.symm, hv⟩)
  · exact (Finset.erase_eq_of_notMem hu).symm

/-- Single specialization step strictly shrinks the pattern language whenever `a0 ≠ a1`:
    if `u ∈ patVars r` and `target` is either `Sym.const c` or `Sym.var v` with `v ∈ patVars r` (`v ≠ u`),
    then `patLang α (substSingleVar u target r) ⊂ patLang α r` and `#var` drops by exactly `1`. -/
theorem substSingleVar_strict_step {α : Type} [DecidableEq α] {a0 a1 : α} (hne : a0 ≠ a1)
    {u : Nat} {target : Sym α} {r : List (Sym α)}
    (hu : u ∈ patVars r)
    (ht : (∃ c : α, target = Sym.const c) ∨ (∃ v ∈ patVars r, u ≠ v ∧ target = Sym.var v)) :
    patVars (substSingleVar u target r) = (patVars r).erase u ∧
    (patVars (substSingleVar u target r)).card + 1 = (patVars r).card ∧
    patLang α (substSingleVar u target r) ⊂ patLang α r := by
  have hpv_eq : patVars (substSingleVar u target r) = (patVars r).erase u := by
    rcases ht with ⟨c, rfl⟩ | ⟨v, hv, huv, rfl⟩
    · exact patVars_substSingleVar_const u c r
    · exact patVars_substSingleVar_var_of_mem huv hv
  have hcard : (patVars (substSingleVar u target r)).card + 1 = (patVars r).card := by
    rw [hpv_eq]
    exact Finset.card_erase_add_one hu
  refine ⟨hpv_eq, hcard, patLang_sub_of_morphic (substSingleVar_isMorphic u target r), fun hrev => ?_⟩
  have hle := card_patVars_le_of_eq_length_sub hne (substSingleVar_length u target r).symm hrev
  omega

/-- Maximum variable index `+ 1` occurring in `p`, so every `y ≥ freshBase p` is fresh for `p`. -/
def freshBase {α : Type} : List (Sym α) → Nat
  | [] => 0
  | Sym.const _ :: rest => freshBase rest
  | Sym.var x :: rest => max (x + 1) (freshBase rest)

theorem lt_freshBase_of_mem_patVars {α : Type} {x : Nat} {p : List (Sym α)}
    (hx : x ∈ patVars p) : x < freshBase p := by
  induction p with
  | nil => simp at hx
  | cons s rest ih =>
      cases s with
      | const _ => simp [freshBase]; exact ih hx
      | var y =>
          simp only [patVars_var, Finset.mem_insert] at hx
          simp only [freshBase]
          rcases hx with rfl | hrest
          · omega
          · have h1 := ih hrest; omega

/-- Phase-1 chain from `[var base]` to `regPatFrom α base (m + 1)` of length `m`. -/
def phase1Chain (α : Type) (base : Nat) : Nat → List (List (Sym α))
  | 0 => [regPatFrom α base 1]
  | m + 1 => phase1Chain α base m ++ [regPatFrom α base (m + 2)]

theorem isDescending_append_step {α : Type} {ch : List (List (Sym α))} {last next : List (Sym α)}
    (hch : IsDescendingPatChain α ch)
    (hne_ch : ch ≠ [])
    (hlast : chainLastD [] ch = last)
    (hnext_ne : next ≠ [])
    (hstep : patLang α next ⊂ patLang α last) :
    IsDescendingPatChain α (ch ++ [next]) ∧ chainLastD [] (ch ++ [next]) = next := by
  induction ch with
  | nil => exact absurd rfl hne_ch
  | cons a tail ih =>
      cases tail with
      | nil =>
          dsimp [chainLastD] at hlast
          subst hlast
          refine ⟨⟨hch, hstep, hnext_ne⟩, rfl⟩
      | cons b rest =>
          rcases hch with ⟨ha, hab, htail⟩
          have hlast' : chainLastD [] (b :: rest) = last := by
            simpa [chainLastD] using hlast
          rcases ih htail (List.cons_ne_nil b rest) hlast' with ⟨hdesc', hlast_app⟩
          refine ⟨⟨ha, hab, hdesc'⟩, ?_⟩
          simpa [chainLastD] using hlast_app

theorem phase1Chain_spec {α : Type} (a0 : α) (base m : Nat) :
    (phase1Chain α base m).length = m + 1 ∧
    (phase1Chain α base m).headD [] = [Sym.var base] ∧
    chainLastD [] (phase1Chain α base m) = regPatFrom α base (m + 1) ∧
    IsDescendingPatChain α (phase1Chain α base m) := by
  induction m with
  | zero =>
      refine ⟨rfl, rfl, rfl, ?_⟩
      simp [phase1Chain, IsDescendingPatChain, regPatFrom]
  | succ m ih =>
      rcases ih with ⟨hlen, hhead, hlast, hdesc⟩
      have hne_ch : phase1Chain α base m ≠ [] :=
        List.length_pos_iff.mp (by omega)
      have hnext_ne : regPatFrom α base (m + 2) ≠ [] := by simp [regPatFrom]
      rcases isDescending_append_step hdesc hne_ch hlast hnext_ne
        (regPatFrom_strict_step a0 base m) with ⟨hdesc', hlast'⟩
      have hhead' : (phase1Chain α base (m + 1)).headD [] = [Sym.var base] := by
        cases hch : phase1Chain α base m with
        | nil => exact absurd hch hne_ch
        | cons first rest =>
            rw [hch] at hhead
            simp [phase1Chain, hch]
            exact hhead
      refine ⟨?_, hhead', hlast', hdesc'⟩
      simp [phase1Chain, hlen]




theorem audit_subst_fix {α : Type} (u : Nat) (t : Sym α) (p : List (Sym α)) (hu : u ∉ patVars p) :
    substSingleVar u t p = p := by
  induction p with
  | nil => rfl
  | cons a p ih =>
    cases a with
    | const c => exact congrArg (List.cons (Sym.const c)) (ih hu)
    | var x =>
      have hxu : x ≠ u := by intro h; subst u; exact hu (Finset.mem_insert_self _ _)
      have hnot : u ∉ patVars p := fun h => hu (Finset.mem_insert_of_mem h)
      simpa [substSingleVar,hxu] using congrArg (List.cons (Sym.var x)) (ih hnot)
theorem audit_subst_center {α : Type} (u : Nat) (t : Sym α) (p q : List (Sym α))
    (hp : u ∉ patVars p) (hq : u ∉ patVars q) :
    substSingleVar u t (p ++ Sym.var u :: q) = (p++[t])++q := by
  have hl := audit_subst_fix u t p hp
  have hr := audit_subst_fix u t q hq
  simpa [substSingleVar, List.append_assoc] using congrArg₂ (fun a b => a ++ t :: b) hl hr
theorem audit_morph_fix {α : Type} (φ : PatMorph α) (p : List (Sym α))
    (h : ∀ x ∈ patVars p, φ.toFun x = [Sym.var x]) : applyMorph φ p = p := by
  induction p with
  | nil => rfl
  | cons a p ih =>
    cases a with
    | const c => exact congrArg (List.cons (Sym.const c)) (ih h)
    | var x =>
      have hh := h x (Finset.mem_insert_self _ _)
      have ht := ih (fun y hy => h y (Finset.mem_insert_of_mem hy))
      simp [applyMorph, applyMorphSym, hh, ht]
theorem audit_excess_append_le {α : Type} (a b : List (Sym α)) : excess a ≤ excess (a++b) := by
  unfold excess
  rw [List.length_append, patVars_append]
  have hcu := Finset.card_union_le (patVars a) (patVars b)
  have hca := patVars_card_le_length a
  have hcb := patVars_card_le_length b
  omega

/-- Phase-2 token-by-token specialization from `pre ++ regPatFrom α cur p_rem.length` to `pre ++ p_rem`,
    keeping already-processed prefix `pre` fixed and replacing each fresh variable `Sym.var cur` in the
    remaining suffix `p_rem` either by `Sym.const c` (1 step!), by an already-seen variable `Sym.var x`
    in `patVars pre` (1 step!), or by renaming `Sym.var cur ↦ Sym.var x` when `x ∉ patVars pre`
    (0 strict steps — preserves the language identically!). -/
theorem phase2_from_fresh_reg {α : Type} [DecidableEq α] {a0 a1 : α} (hne : a0 ≠ a1)
    (p : List (Sym α)) (hp : p ≠ []) :
    ∃ ch2 : List (List (Sym α)),
      ch2.length = excess p + 1 ∧
      patLang α (ch2.headD []) = patLang α (regPatFrom α (freshBase p) p.length) ∧
      patLang α (chainLastD [] ch2) = patLang α p ∧
      IsDescendingPatChain α ch2 := by
  -- Induct over suffix `rem` with invariant:
  -- `pre` uses only variables `< freshBase p`, `cur ≥ freshBase p`,
  -- current pattern is `pre ++ regPatFrom α cur rem.length` (whose language equals `regPatFrom` at start when `pre = []`),
  -- and number of strict steps taken from `pre ++ regPatFrom α cur rem.length` to `pre ++ rem` is
  -- `(pre.length + rem.length - (patVars (pre ++ rem)).card) - (pre.length - (patVars pre).card)`!
  have hloop : ∀ (rem pre : List (Sym α)) (cur : Nat),
      pre ++ rem ≠ [] →
      freshBase p ≤ cur →
      (∀ z ∈ patVars pre, z < freshBase p) →
      (∀ z ∈ patVars rem, z < freshBase p) →
      ∃ ch : List (List (Sym α)),
        ch.length = (excess (pre ++ rem) - excess pre) + 1 ∧
        patLang α (ch.headD []) = patLang α (pre ++ regPatFrom α cur rem.length) ∧
        chainLastD [] ch = pre ++ rem ∧
        IsDescendingPatChain α ch := by
    intro rem
    induction rem with
    | nil =>
        intro pre cur hne_pr _ _ _
        simp only [List.append_nil, List.length_nil, regPatFrom, Nat.sub_self, Nat.zero_add]
        exact ⟨[pre], rfl, rfl, rfl, by simpa [IsDescendingPatChain] using hne_pr⟩
    | cons tok rest ih =>
        intro pre cur hne_pr hcur hpre_lt hrem_lt
        have htok_lt : ∀ z ∈ patVars [tok], z < freshBase p :=
          fun z hz => hrem_lt z (by rw [show tok :: rest = [tok] ++ rest from rfl, patVars_append]; exact Finset.mem_union_left _ hz)
        have hrest_lt : ∀ z ∈ patVars rest, z < freshBase p :=
          fun z hz => hrem_lt z (by rw [show tok :: rest = [tok] ++ rest from rfl, patVars_append]; exact Finset.mem_union_right _ hz)
        let r_start := pre ++ (Sym.var cur :: regPatFrom α (cur + 1) rest.length)
        have hr_start_eq : pre ++ regPatFrom α cur (tok :: rest).length = r_start := rfl
        -- Notice `cur` occurs in `r_start`, and `cur` does NOT occur in `pre` or `regPatFrom α (cur + 1) rest.length`!
        have hcur_not_pre : cur ∉ patVars pre := by
          intro hm; have hlt := hpre_lt cur hm; omega
        have hcur_not_tail : cur ∉ patVars (regPatFrom α (cur + 1) rest.length) := by
          rw [mem_patVars_regPatFrom]; omega
        have hcur_mem_start : cur ∈ patVars r_start := by
          dsimp [r_start]; rw [patVars_append, Finset.mem_union]
          exact Or.inr (Finset.mem_insert_self cur _)
        cases tok with
        | const c =>
            -- 1 strict step: `substSingleVar cur (Sym.const c) r_start = (pre ++ [Sym.const c]) ++ regPatFrom α (cur + 1) rest.length`!
            let r_next := (pre ++ [Sym.const c]) ++ regPatFrom α (cur + 1) rest.length
            have hsubst_eq : substSingleVar cur (Sym.const c) r_start = r_next := by
              exact audit_subst_center cur (Sym.const c) pre _ hcur_not_pre hcur_not_tail
            have hstep := (substSingleVar_strict_step hne hcur_mem_start (Or.inl ⟨c, rfl⟩)).2.2
            rw [hsubst_eq] at hstep
            have hpre_next_lt : ∀ z ∈ patVars (pre ++ [Sym.const c]), z < freshBase p := by
              intro z hz; rw [patVars_append] at hz; simp at hz; exact hpre_lt z hz
            have hne_next : (pre ++ [Sym.const c]) ++ rest ≠ [] := by simp
            rcases ih (pre ++ [Sym.const c]) (cur + 1) hne_next (by omega) hpre_next_lt hrest_lt
              with ⟨ch_rest, hlen_r, hhead_r, hlast_r, hdesc_r⟩
            have hch_ne : ch_rest ≠ [] := List.length_pos_iff.mp (by omega)
            cases hch : ch_rest with
            | nil => exact absurd hch hch_ne
            | cons u ut =>
                rw [hch] at hhead_r hlen_r hlast_r hdesc_r
                dsimp at hhead_r
                rw [← hhead_r] at hstep
                have hr_ne : r_start ≠ [] := by dsimp [r_start]; simp
                have hex_pre_next : excess (pre ++ [Sym.const c]) = excess pre + 1 := by
                  unfold excess
                  rw [patVars_append, List.length_append]
                  simp only [patVars, Finset.union_empty, List.length_singleton]
                  have hv := patVars_card_le_length pre
                  omega
                have hex_le : excess (pre ++ [Sym.const c]) ≤ excess ((pre ++ [Sym.const c]) ++ rest) := by
                  unfold excess
                  have h1 : ∀ a b : List (Sym α), a.length - (patVars a).card ≤ (a ++ b).length - (patVars (a ++ b)).card := by
                    intro a b
                    rw [List.length_append, patVars_append]
                    have hcu : (patVars a ∪ patVars b).card ≤ (patVars a).card + (patVars b).card :=
                      Finset.card_union_le _ _
                    have hca := patVars_card_le_length a
                    have hcb := patVars_card_le_length b
                    omega
                  exact h1 _ _
                have hassoc : (pre ++ [Sym.const c]) ++ rest = pre ++ (Sym.const c :: rest) := by
                  simp [List.append_assoc]
                refine ⟨r_start :: u :: ut, ?_, rfl, ?_, ⟨hr_ne, hstep, hdesc_r⟩⟩
                · simp only [List.length_cons] at hlen_r ⊢
                  rw [hassoc] at hlen_r hex_le
                  omega
                · simpa [chainLastD, hassoc] using hlast_r
        | var x =>
            have hx_lt : x < freshBase p := htok_lt x (Finset.mem_singleton_self x)
            have hx_ne_cur : cur ≠ x := by omega
            by_cases hx_in : x ∈ patVars pre
            · -- `x` ALREADY occurred in `pre`: 1 strict merge step `cur ↦ Sym.var x`!
              let r_next := (pre ++ [Sym.var x]) ++ regPatFrom α (cur + 1) rest.length
              have hsubst_eq : substSingleVar cur (Sym.var x) r_start = r_next := by
                exact audit_subst_center cur (Sym.var x) pre _ hcur_not_pre hcur_not_tail
              have hx_mem_start : x ∈ patVars r_start := by
                dsimp [r_start]; rw [patVars_append, Finset.mem_union]; exact Or.inl hx_in
              have hstep := (substSingleVar_strict_step hne hcur_mem_start
                (Or.inr ⟨x, hx_mem_start, hx_ne_cur, rfl⟩)).2.2
              rw [hsubst_eq] at hstep
              have hpre_next_lt : ∀ z ∈ patVars (pre ++ [Sym.var x]), z < freshBase p := by
                intro z hz; rw [patVars_append, Finset.mem_union] at hz
                rcases hz with h1 | h2
                · exact hpre_lt z h1
                · simp at h2; subst h2; exact hx_lt
              rcases ih (pre ++ [Sym.var x]) (cur + 1) (by simp) (by omega) hpre_next_lt hrest_lt
                with ⟨ch_rest, hlen_r, hhead_r, hlast_r, hdesc_r⟩
              have hch_ne : ch_rest ≠ [] := List.length_pos_iff.mp (by omega)
              cases hch : ch_rest with
              | nil => exact absurd hch hch_ne
              | cons u ut =>
                  rw [hch] at hhead_r hlen_r hlast_r hdesc_r
                  dsimp at hhead_r
                  rw [← hhead_r] at hstep
                  have hr_ne : r_start ≠ [] := by dsimp [r_start]; simp
                  have hex_pre_next : excess (pre ++ [Sym.var x]) = excess pre + 1 := by
                    unfold excess
                    rw [patVars_append, List.length_append]
                    have hu_eq : patVars pre ∪ patVars ([Sym.var x] : List (Sym α)) = patVars pre := by
                      ext z; simp only [Finset.mem_union, patVars, Finset.mem_insert,
                        Finset.notMem_empty, or_false]
                      exact ⟨fun h => h.elim id (fun hzx => hzx ▸ hx_in), Or.inl⟩
                    rw [hu_eq, List.length_singleton]
                    have hv := patVars_card_le_length pre
                    omega
                  have hex_le : excess (pre ++ [Sym.var x]) ≤ excess ((pre ++ [Sym.var x]) ++ rest) := by
                    exact audit_excess_append_le _ _
                  have hassoc : (pre ++ [Sym.var x]) ++ rest = pre ++ (Sym.var x :: rest) := by
                    simp [List.append_assoc]
                  refine ⟨r_start :: u :: ut, ?_, rfl, ?_, ⟨hr_ne, hstep, hdesc_r⟩⟩
                  · simp only [List.length_cons] at hlen_r ⊢
                    rw [hassoc] at hlen_r hex_le
                    omega
                  · simpa [chainLastD, hassoc] using hlast_r
            · -- `x ∉ patVars pre`: `Sym.var cur` and `Sym.var x` are BOTH fresh outside `pre` and `regPatFrom`!
              -- So `patLang α ((pre ++ [Sym.var x]) ++ regPatFrom ...) = patLang α r_start` (0 strict steps)!
              let r_renamed := (pre ++ [Sym.var x]) ++ regPatFrom α (cur + 1) rest.length
              have hlang_eq : patLang α r_renamed = patLang α r_start := by
                have hx_not_tail : x ∉ patVars (regPatFrom α (cur + 1) rest.length) := by
                  rw [mem_patVars_regPatFrom]; omega
                -- Bidirectional morphic renaming swapping `cur` and `x`!
                let swapMorph : PatMorph α :=
                  { toFun := fun z =>
                      if z = cur then [Sym.var x]
                      else if z = x then [Sym.var cur]
                      else [Sym.var z]
                    nonempty := fun z => by split_ifs <;> simp }
                have hpre_swap : applyMorph swapMorph pre = pre := by
                  apply audit_morph_fix
                  intro z hz
                  have hc : z ≠ cur := fun e => hcur_not_pre (e ▸ hz)
                  have hx : z ≠ x := fun e => hx_in (e ▸ hz)
                  simp [swapMorph,hc,hx]
                have htail_swap : applyMorph swapMorph (regPatFrom α (cur + 1) rest.length) =
                    regPatFrom α (cur + 1) rest.length := by
                  generalize rest.length = L
                  have haux : ∀ b L, cur < b → x < b →
                      applyMorph swapMorph (regPatFrom α b L) = regPatFrom α b L := by
                    intro b L
                    induction L generalizing b with
                    | zero => intros; rfl
                    | succ L' ihl =>
                        intro hcb hxb
                        have hbc : b ≠ cur := by omega
                        have hbx : b ≠ x := by omega
                        simp only [regPatFrom, applyMorph, applyMorphSym, swapMorph, hbc, hbx,
                          ↓reduceIte, List.singleton_append]
                        congr 1; exact ihl (b + 1) (by omega) (by omega)
                  exact haux (cur + 1) L (by omega) (by omega)
                have hm1 : IsMorphic r_start r_renamed := by
                  refine ⟨swapMorph, ?_⟩
                  dsimp [r_start, r_renamed]
                  rw [applyMorph_append, hpre_swap]
                  simp only [applyMorph, applyMorphSym, swapMorph, ↓reduceIte,
                    List.singleton_append, htail_swap, List.append_assoc]
                have hm2 : IsMorphic r_renamed r_start := by
                  refine ⟨swapMorph, ?_⟩
                  dsimp [r_start, r_renamed]
                  rw [List.append_assoc, applyMorph_append, hpre_swap]
                  have hxc : x ≠ cur := Ne.symm hx_ne_cur
                  simp only [List.singleton_append, applyMorph, applyMorphSym, swapMorph, hxc,
                    ↓reduceIte, htail_swap]
                exact Set.Subset.antisymm (patLang_sub_of_morphic hm1) (patLang_sub_of_morphic hm2)
              have hpre_next_lt : ∀ z ∈ patVars (pre ++ [Sym.var x]), z < freshBase p := by
                intro z hz; rw [patVars_append, Finset.mem_union] at hz
                rcases hz with h1 | h2
                · exact hpre_lt z h1
                · simp at h2; subst h2; exact hx_lt
              have hex_pre_eq : excess (pre ++ [Sym.var x]) = excess pre := by
                unfold excess
                rw [patVars_append, List.length_append, List.length_singleton]
                have hu_eq : (patVars pre ∪ patVars ([Sym.var x] : List (Sym α))).card =
                    (patVars pre).card + 1 := by
                  have h2 : patVars pre ∪ patVars ([Sym.var x] : List (Sym α)) =
                      insert x (patVars pre) := by
                    ext z; simp [or_comm]
                  rw [h2, Finset.card_insert_of_notMem hx_in]
                rw [hu_eq]; omega
              rcases ih (pre ++ [Sym.var x]) (cur + 1) (by simp) (by omega) hpre_next_lt hrest_lt
                with ⟨ch_rest, hlen_r, hhead_r, hlast_r, hdesc_r⟩
              have hassoc : (pre ++ [Sym.var x]) ++ rest = pre ++ (Sym.var x :: rest) := by
                simp [List.append_assoc]
              rw [hassoc, hex_pre_eq] at hlen_r
              rw [hassoc] at hlast_r
              refine ⟨ch_rest, hlen_r, ?_, hlast_r, hdesc_r⟩
              rw [hhead_r]
              exact hlang_eq
  rcases hloop p [] (freshBase p) (by simpa using hp) (le_refl _) (by simp)
    (fun z hz => lt_freshBase_of_mem_patVars hz) with ⟨ch2, hlen2, hhead2, hlast2, hdesc2⟩
  have hex0 : excess ([] : List (Sym α)) = 0 := by simp [excess]
  simp only [List.nil_append, hex0, Nat.sub_zero] at hlen2 hhead2 hlast2
  exact ⟨ch2, hlen2, hhead2, by rw [hlast2], hdesc2⟩

/-- Helper gluing two descending pattern chains whose boundary pattern languages match. -/
theorem glue_descending_chains {α : Type} {ch1 ch2 : List (List (Sym α))}
    (h1 : IsDescendingPatChain α ch1) (h2 : IsDescendingPatChain α ch2)
    (hne1 : ch1 ≠ []) (hne2 : ch2 ≠ [])
    (hmatch : patLang α (chainLastD [] ch1) = patLang α (ch2.headD [])) :
    ∃ ch : List (List (Sym α)),
      ch.length = ch1.length + ch2.length - 1 ∧
      ch.headD [] = ch1.headD [] ∧
      patLang α (chainLastD [] ch) = patLang α (chainLastD [] ch2) ∧
      IsDescendingPatChain α ch := by
  cases ch2 with
  | nil => exact absurd rfl hne2
  | cons b0 tail2 =>
      cases tail2 with
      | nil =>
          dsimp [chainLastD] at hmatch ⊢
          exact ⟨ch1, by simp, rfl, hmatch, h1⟩
      | cons b1 rest2 =>
          rcases h2 with ⟨_, hb1_b0, hdesc_b1⟩
          dsimp at hmatch
          rw [← hmatch] at hb1_b0
          -- Append `(b1 :: rest2)` onto `ch1`
          have happ : ∀ (c : List (List (Sym α))),
              c ≠ [] →
              IsDescendingPatChain α c →
              patLang α b1 ⊂ patLang α (chainLastD [] c) →
              IsDescendingPatChain α (c ++ b1 :: rest2) ∧
              chainLastD [] (c ++ b1 :: rest2) = chainLastD [] (b1 :: rest2) := by
            intro c
            induction c with
            | nil => intro hne; exact absurd rfl hne
            | cons a ct ih =>
                intro _ hdc hlink
                cases ct with
                | nil =>
                    dsimp [chainLastD] at hlink
                    exact ⟨⟨hdc, hlink, hdesc_b1⟩, rfl⟩
                | cons a2 ct2 =>
                    rcases hdc with ⟨ha, ha2, hd_ct⟩
                    have hlink' : patLang α b1 ⊂ patLang α (chainLastD [] (a2 :: ct2)) := by
                      simpa [chainLastD] using hlink
                    rcases ih (List.cons_ne_nil a2 ct2) hd_ct hlink' with ⟨hd_res, hl_res⟩
                    refine ⟨⟨ha, ha2, hd_res⟩, ?_⟩
                    simpa [chainLastD] using hl_res
          rcases happ ch1 hne1 h1 hb1_b0 with ⟨hd_glued, hl_glued⟩
          have hhead_glued : (ch1 ++ b1 :: rest2).headD [] = ch1.headD [] := by
            cases ch1 with
            | nil => exact absurd rfl hne1
            | cons x xs => rfl
          have hlen1_pos : 1 ≤ ch1.length := List.length_pos_iff.mpr hne1
          refine ⟨ch1 ++ b1 :: rest2, ?_, hhead_glued, ?_, hd_glued⟩
          · simp only [List.length_append, List.length_cons]
            omega
          · rw [hl_glued]; rfl

/-- **Proposition N1 (Part 1 — Universal Constructive Inclusion-Chain Lower Bound)**:
    For every alphabet `α` with `a0 ≠ a1` and every non-empty pattern `p`, there exists a strict
    inclusion chain of length `luoMeasure p - 1 = 2|p| - #var(p) - 1` from `L_α(x₀)` to `L_α(p)`. -/
theorem constructive_inclusion_chain_exists {α : Type} [DecidableEq α] {a0 a1 : α} (hne : a0 ≠ a1)
    (p : List (Sym α)) (hp : p ≠ []) :
    ∃ chain : List (List (Sym α)), IsStrictInclusionChain α p (luoMeasure p - 1) chain := by
  have hplen_pos : 1 ≤ p.length := List.length_pos_iff.mpr hp
  let m := p.length - 1
  have hm_eq : m + 1 = p.length := by omega
  rcases phase1Chain_spec a0 (freshBase p) m with ⟨hlen1, hhead1, hlast1, hdesc1⟩
  rcases phase2_from_fresh_reg hne p hp with ⟨ch2, hlen2, hhead2, hlast2, hdesc2⟩
  rw [hm_eq] at hlast1
  have hmatch : patLang α (chainLastD [] (phase1Chain α (freshBase p) m)) =
      patLang α (ch2.headD []) := by
    rw [hlast1, hhead2]
  have hne1 : phase1Chain α (freshBase p) m ≠ [] := List.length_pos_iff.mp (by omega)
  have hne2 : ch2 ≠ [] := List.length_pos_iff.mp (by omega)
  rcases glue_descending_chains hdesc1 hdesc2 hne1 hne2 hmatch with
    ⟨chain, hlen_c, hhead_c, hlast_c, hdesc_c⟩
  refine ⟨chain, ?_, ?_, ?_, hdesc_c⟩
  · have hmu := luoMeasure_eq_length_add_excess p
    omega
  · rw [hhead_c, hhead1, patLang_single_var, patLang_single_var]
  · rw [hlast_c, hlast2]

/-- Combining Constructive Lower Bound (`Proposition N1`) + Conditional Upper Bound (`Defs.lean`):
    if `LuoOriginalConjecture1 α` holds over `α` (with `a0 ≠ a1`), then `LuoOriginalQuestion2 α`
    holds with exact equality `ID_α(p) = 2|p| - #var(p) - 1` for every non-empty pattern `p`. -/
theorem question2_of_conjecture1 {α : Type} [DecidableEq α] {a0 a1 : α} (hne : a0 ≠ a1)
    (hconj : LuoOriginalConjecture1 α) :
    LuoOriginalQuestion2 α := by
  intro p hp
  exact ⟨constructive_inclusion_chain_exists hne p hp,
         fun k chain hch => chain_len_le_of_conjecture1 hconj hp hch⟩


end PatlangInclusionDepth
