import PatlangInclusionDepth.CofiniteAllExcess

/-!
# Theorems N6 & N7: Bidirectional Singleton-Run Compression, Retraction Binarization
# (with `Fin 3` Reverse Counterexample), Compressed Length Bound `|p| ≤ 4 E(q) + 2`,
# and All-Length Compressed Union-Measure Exclusion for `Δ = |p| - |q| = 1` (`0 sorry`)

Independently audits and formalizes with `0 sorry`:
1. **Retraction Binarization & Reverse Counterexample**:
   - Forward retraction `binarizePat a0 : List (Sym α) → List (Sym Bool)` preserves `length`,
     `patVars`, `excess`, and `luoMeasure` identically (handling constants outside `{a0, a1}`
     without vacuous collapse), maps `patLang α p ⊆ patLang α q` to
     `patLang Bool (binarizePat a0 p) ⊆ patLang Bool (binarizePat a0 q)`, maps
     `shortestSlice α p ⊆ oneStepSlice α q` to
     `shortestSlice Bool (binarizePat a0 p) ⊆ oneStepSlice Bool (binarizePat a0 q)`, and reduces
     `LuoOriginalConjecture1 α` and `LuoOriginalQuestion2 α` for **every** `|α| ≥ 2` to `Bool`
     (`luoConjecture1_of_bool`, `luoQuestion2_of_bool`).
   - Formal counterexample to reverse binarization (`reverse_binarization_fails_fin3`):
     over `Fin 3`, `[2, 0, 0, 1, 0] ∈ shortestSlice (Fin 3) p₃ \ patLang (Fin 3) q₃` even though
     `patLang Bool p₂ ⊂ patLang Bool q₂`.
2. **Bidirectional Adjacent-Singleton Compression at `Δ = 1`**:
   - Exact cylinder equivalence `mem_oneStepSlice_adj_singleton_iff` on `q` and surjective
     projection on `p`, yielding the bidirectional slice equivalence
     `adj_singleton_shortestSlice_sub_iff`.
   - Exact forward excess accounting (`excess q' = excess q`, `excess (deleteIdx k p) ≤ excess p`)
     and exact reverse counterexample-lifting accounting (`excess_insert_fresh_singleton` keeps
     `E(p) = E(p')`, whereas `excess_insert_const` raises `E(p) = E(p') + 1`).
3. **Sharp Compressed Length Bound & Iterative Full Reduction**:
   - When `HasNoAdjSingletons q` holds, `countTrue (isSingTok q) q ≤ 2 * excess q + 1`,
     `q.length ≤ 4 * excess q + 1`, and for `p.length = q.length + 1`,
     `p.length ≤ 4 * excess q + 2` (`≤ 10` at `E(q) = 2`, `≤ 14` at `E(q) = 3`).
   - Full iterative reduction `exists_compressed_delta_one_reduction` and conditional all-length
     lifting theorem `all_length_delta_one_of_compressed_bool_bound`.
4. **All-Length Compressed Union-Measure Exclusion (`delta_one_exponential_excess_bound`)**:
   - Proves **unconditionally for all lengths `|p| = |q| + 1` and all alphabets `|α| ≥ 2`**:
     `shortestSlice α p ⊆ oneStepSlice α q → 2 ^ (excess q - excess p) ≤ 2 * excess q + 1`.
-/

namespace PatlangInclusionDepth

/-! ### 1. Shortest-Word Slice, One-Step Slice, and `deleteIdx` Foundations -/

/-- Shortest-word slice `S_α(p) = L_α(p) ∩ α^{|p|}`. -/
def shortestSlice (α : Type) (p : List (Sym α)) : Set (List α) :=
  { w : List α | w ∈ patLang α p ∧ w.length = p.length }

/-- One-step slice `X_α(q) = L_α(q) ∩ α^{|q| + 1}`. -/
def oneStepSlice (α : Type) (q : List (Sym α)) : Set (List α) :=
  { w : List α | w ∈ patLang α q ∧ w.length = q.length + 1 }

theorem shortestSlice_sub_oneStepSlice_of_patLang_sub {α : Type} {p q : List (Sym α)}
    (hlen : p.length = q.length + 1) (hsub : patLang α p ⊆ patLang α q) :
    shortestSlice α p ⊆ oneStepSlice α q := by
  rintro w ⟨hw, hwl⟩
  exact ⟨hsub hw, by omega⟩

theorem mem_shortestSlice_iff_unit {α : Type} (a0 : α) (p : List (Sym α)) (w : List α) :
    w ∈ shortestSlice α p ↔ ∃ f : Nat → α, p.map (evalUnitSym f) = w := by
  constructor
  · rintro ⟨⟨h, rfl⟩, hlen⟩
    obtain ⟨f,hf⟩ := exists_unit_eval_of_eq_length a0 h p hlen
    exact ⟨f,hf.symm⟩
  · rintro ⟨f, rfl⟩
    refine ⟨⟨unitSubst f, evalPat_unitSubst f p⟩, by simp⟩

/-- Delete the element at 0-based index `k` from a list. -/
def deleteIdx {β : Type} : Nat → List β → List β
  | _, [] => []
  | 0, _ :: xs => xs
  | k + 1, x :: xs => x :: deleteIdx k xs

theorem deleteIdx_length {β : Type} :
    ∀ (k : Nat) (l : List β), k < l.length → (deleteIdx k l).length + 1 = l.length
  | _, [], h => by simp at h
  | 0, _ :: _, _ => by simp [deleteIdx]
  | k + 1, _ :: xs, h => by
      simp only [List.length_cons] at h
      simp only [deleteIdx, List.length_cons]
      have ih := deleteIdx_length k xs (by omega)
      omega

theorem deleteIdx_append_add {β : Type} :
    ∀ (u v : List β) (i : Nat), deleteIdx (u.length + i) (u ++ v) = u ++ deleteIdx i v
  | [], _, _ => by simp
  | _ :: xs, v, i => by
      simp only [List.length_cons, Nat.succ_add, List.cons_append, deleteIdx]
      rw [deleteIdx_append_add xs v i]

theorem split_at_index {β : Type} :
    ∀ (k : Nat) (l : List β), k < l.length →
      ∃ (pre : List β) (d : β) (suf : List β),
        pre.length = k ∧ l = pre ++ [d] ++ suf ∧ deleteIdx k l = pre ++ suf
  | _, [], h => by simp at h
  | 0, d :: xs, _ => ⟨[], d, xs, rfl, by simp, rfl⟩
  | k + 1, x :: xs, h => by
      simp only [List.length_cons] at h
      rcases split_at_index k xs (by omega) with ⟨pre, d, suf, hpre_len, hxs_eq, hdel_eq⟩
      refine ⟨x :: pre, d, suf, by simp [hpre_len], ?_, ?_⟩
      · simp [hxs_eq, List.append_assoc]
      · simp [deleteIdx, hdel_eq]

theorem deleteIdx_map {β γ : Type} (g : β → γ) :
    ∀ (k : Nat) (l : List β), deleteIdx k (l.map g) = (deleteIdx k l).map g
  | k, [] => by cases k <;> rfl
  | 0, _ :: _ => rfl
  | k + 1, _ :: xs => by simp [deleteIdx, deleteIdx_map g k xs]

theorem list_len_eq_one {β : Type} {l : List β} (hl : l.length = 1) :
    ∃ c : β, l = [c] := by
  cases l with
  | nil => simp at hl
  | cons c tail =>
      cases tail with
      | nil => exact ⟨c, rfl⟩
      | cons _ _ => simp at hl

theorem list_len_eq_two {β : Type} {l : List β} (hl : l.length = 2) :
    ∃ c₁ c₂ : β, l = [c₁, c₂] := by
  cases l with
  | nil => simp at hl
  | cons c₁ t₁ =>
      cases t₁ with
      | nil => simp at hl
      | cons c₂ t₂ =>
          cases t₂ with
          | nil => exact ⟨c₁, c₂, rfl⟩
          | cons _ _ => simp at hl

theorem append_eq_of_len_eq {β : Type} :
    ∀ {l₁ l₂ r₁ r₂ : List β}, l₁.length = l₂.length → l₁ ++ r₁ = l₂ ++ r₂ → l₁ = l₂ ∧ r₁ = r₂
  | [], [], _, _, _, heq => ⟨rfl, heq⟩
  | [], _ :: _, _, _, hlen, _ => by simp at hlen
  | _ :: _, [], _, _, hlen, _ => by simp at hlen
  | _ :: _, _ :: _, _, _, hlen, heq => by
      simp only [List.length_cons] at hlen
      simp only [List.cons_append, List.cons.injEq] at heq
      rcases append_eq_of_len_eq (by omega) heq.2 with ⟨hl, hr⟩
      rw [heq.1, hl]
      exact ⟨rfl, hr⟩

/-! ### 2. Retraction Binarization & Reverse-Binarization Counterexample (`Fin 3`) -/

/-- Surjective 2-coloring projection `α → Bool` mapping `a0 ↦ false` and every `c ≠ a0 ↦ true`. -/
def toBit {α : Type} [DecidableEq α] (a0 c : α) : Bool :=
  decide (c ≠ a0)

/-- Right-inverse embedding `Bool → α` sending `false ↦ a0` and `true ↦ a1`. -/
def fromBit {α : Type} (a0 a1 : α) : Bool → α
  | false => a0
  | true  => a1

theorem toBit_fromBit {α : Type} [DecidableEq α] {a0 a1 : α} (hne : a0 ≠ a1) (b : Bool) :
    toBit a0 (fromBit a0 a1 b) = b := by
  cases b with
  | false => simp [toBit, fromBit]
  | true => simp [toBit, fromBit, hne.symm]

def binarizeSym {α : Type} [DecidableEq α] (a0 : α) : Sym α → Sym Bool
  | Sym.const c => Sym.const (toBit a0 c)
  | Sym.var x   => Sym.var x

def binarizePat {α : Type} [DecidableEq α] (a0 : α) (p : List (Sym α)) : List (Sym Bool) :=
  p.map (binarizeSym a0)

@[simp] theorem binarizePat_length {α : Type} [DecidableEq α] (a0 : α) (p : List (Sym α)) :
    (binarizePat a0 p).length = p.length := by
  simp [binarizePat]

@[simp] theorem patVars_binarizePat {α : Type} [DecidableEq α] (a0 : α) (p : List (Sym α)) :
    patVars (binarizePat a0 p) = patVars p := by
  induction p with
  | nil => rfl
  | cons s rest ih =>
      unfold binarizePat at ih ⊢
      cases s <;> simp [binarizeSym, patVars, ih]

@[simp] theorem excess_binarizePat {α : Type} [DecidableEq α] (a0 : α) (p : List (Sym α)) :
    excess (binarizePat a0 p) = excess p := by
  unfold excess; simp

@[simp] theorem luoMeasure_binarizePat {α : Type} [DecidableEq α] (a0 : α) (p : List (Sym α)) :
    luoMeasure (binarizePat a0 p) = luoMeasure p := by
  unfold luoMeasure; simp

def pushSubstToBool {α : Type} [DecidableEq α] (a0 : α) (g : GroundSubst α) : GroundSubst Bool where
  toFun x := (g.toFun x).map (toBit a0)
  nonempty x := fun hnil => g.nonempty x (List.map_eq_nil_iff.mp hnil)

def liftSubstFromBool {α : Type} (a0 a1 : α) (h₂ : GroundSubst Bool) : GroundSubst α where
  toFun x := (h₂.toFun x).map (fromBit a0 a1)
  nonempty x := fun hnil => h₂.nonempty x (List.map_eq_nil_iff.mp hnil)

theorem map_toBit_evalPat {α : Type} [DecidableEq α] (a0 : α) (g : GroundSubst α)
    (q : List (Sym α)) :
    (evalPat g q).map (toBit a0) = evalPat (pushSubstToBool a0 g) (binarizePat a0 q) := by
  induction q with
  | nil => rfl
  | cons s rest ih =>
      cases s <;> simp [binarizePat, binarizeSym, evalPat, evalSym, pushSubstToBool, ih]

theorem map_toBit_evalPat_lift {α : Type} [DecidableEq α] {a0 a1 : α} (hne : a0 ≠ a1)
    (h₂ : GroundSubst Bool) (p : List (Sym α)) :
    (evalPat (liftSubstFromBool a0 a1 h₂) p).map (toBit a0) = evalPat h₂ (binarizePat a0 p) := by
  induction p with
  | nil => rfl
  | cons s rest ih =>
      cases s with
      | const _ => simp [binarizePat, binarizeSym, evalPat, evalSym, ih]
      | var x =>
          simp only [binarizePat, List.map_cons, binarizeSym, evalPat, evalSym,
            liftSubstFromBool, List.map_append, List.map_map, ih]
          have hcomp : (toBit a0 ∘ fromBit a0 a1) = id := by
            funext b; exact toBit_fromBit hne b
          simp [hcomp]; exact ih

/-- **Forward Full-Language Binarization Theorem**:
    For every alphabet `α` (`a0 ≠ a1`), `L_α(p) ⊆ L_α(q)` implies
    `L_Bool(binarizePat a0 p) ⊆ L_Bool(binarizePat a0 q)` while preserving lengths, `excess`,
    and `luoMeasure` identically. -/
theorem patLang_binarizePat_sub {α : Type} [DecidableEq α] {a0 a1 : α} (hne : a0 ≠ a1)
    {p q : List (Sym α)} (hsub : patLang α p ⊆ patLang α q) :
    patLang Bool (binarizePat a0 p) ⊆ patLang Bool (binarizePat a0 q) := by
  rintro w₂ ⟨h₂, rfl⟩
  have hmem_α : evalPat (liftSubstFromBool a0 a1 h₂) p ∈ patLang α q :=
    hsub ⟨liftSubstFromBool a0 a1 h₂, rfl⟩
  rcases hmem_α with ⟨g, hg⟩
  refine ⟨pushSubstToBool a0 g, ?_⟩
  rw [← map_toBit_evalPat a0 g q, hg, map_toBit_evalPat_lift hne h₂ p]

/-- **Forward One-Step Slice Binarization Theorem**:
    If `p.length = q.length + 1` and `shortestSlice α p ⊆ oneStepSlice α q`, then
    `shortestSlice Bool (binarizePat a0 p) ⊆ oneStepSlice Bool (binarizePat a0 q)`. -/
theorem shortestSlice_binarizePat_sub_oneStepSlice {α : Type} [DecidableEq α] {a0 a1 : α}
    (hne : a0 ≠ a1) {p q : List (Sym α)} (hlen : p.length = q.length + 1)
    (hsub : shortestSlice α p ⊆ oneStepSlice α q) :
    shortestSlice Bool (binarizePat a0 p) ⊆ oneStepSlice Bool (binarizePat a0 q) := by
  rintro w₂ ⟨⟨h₂, rfl⟩, hw₂_len⟩
  have hlen_lift : (evalPat (liftSubstFromBool a0 a1 h₂) p).length = p.length := by
    have hm := congrArg List.length (map_toBit_evalPat_lift hne h₂ p)
    simp only [List.length_map, binarizePat_length] at hm hw₂_len
    omega
  have hmem_one : evalPat (liftSubstFromBool a0 a1 h₂) p ∈ oneStepSlice α q :=
    hsub ⟨⟨liftSubstFromBool a0 a1 h₂, rfl⟩, hlen_lift⟩
  rcases hmem_one with ⟨⟨g, hg⟩, _⟩
  refine ⟨⟨pushSubstToBool a0 g, ?_⟩, ?_⟩
  · rw [← map_toBit_evalPat a0 g q, hg, map_toBit_evalPat_lift hne h₂ p]
  · simp only [binarizePat_length] at hw₂_len ⊢; omega

/-- **Universal Binary Reduction of Luo's Conjecture 1 & Question 2**:
    If `LuoOriginalConjecture1 Bool` holds over `Bool`, then `LuoOriginalConjecture1 α` and
    `LuoOriginalQuestion2 α` hold over **every** alphabet `α` possessing two distinct symbols! -/
theorem luoConjecture1_of_bool {α : Type} [DecidableEq α] {a0 a1 : α} (hne : a0 ≠ a1)
    (hbool : LuoOriginalConjecture1 Bool) :
    LuoOriginalConjecture1 α := by
  intro p q hp hq hstrict
  have hlen_le : q.length ≤ p.length := length_le_of_patLang_sub a0 hstrict.1
  by_cases hlen_eq : p.length = q.length
  · exact (equal_length_strict_monotonicity hne hlen_eq hstrict).2
  · have hq_lt_p : q.length < p.length := by omega
    have hsub_b : patLang Bool (binarizePat a0 p) ⊆ patLang Bool (binarizePat a0 q) :=
      patLang_binarizePat_sub hne hstrict.1
    have hstrict_b : patLang Bool (binarizePat a0 p) ⊂ patLang Bool (binarizePat a0 q) := by
      refine ⟨hsub_b, fun hrev => ?_⟩
      have hle_rev := length_le_of_patLang_sub false hrev
      simp only [binarizePat_length] at hle_rev
      omega
    have hp_b : binarizePat a0 p ≠ [] := fun hnil => hp (List.map_eq_nil_iff.mp hnil)
    have hq_b : binarizePat a0 q ≠ [] := fun hnil => hq (List.map_eq_nil_iff.mp hnil)
    have hmu := hbool (binarizePat a0 p) (binarizePat a0 q) hp_b hq_b hstrict_b
    simpa using hmu

theorem luoQuestion2_of_bool {α : Type} [DecidableEq α] {a0 a1 : α} (hne : a0 ≠ a1)
    (hbool : LuoOriginalConjecture1 Bool) :
    LuoOriginalQuestion2 α :=
  question2_of_conjecture1 hne (luoConjecture1_of_bool hne hbool)

def embedBoolSym {α : Type} (a0 a1 : α) : Sym Bool → Sym α
  | Sym.const b => Sym.const (fromBit a0 a1 b)
  | Sym.var x   => Sym.var x

def embedBoolPat {α : Type} (a0 a1 : α) (p : List (Sym Bool)) : List (Sym α) :=
  p.map (embedBoolSym a0 a1)

/-- **Formal Counterexample to Reverse Binarization (`Bool → Fin 3`)**:
    For `p₂ = z₀ z₁ 0 1 z₂` and `q₂ = x y₁ x y₂`, `L_Bool(p₂) ⊂ L_Bool(q₂)` holds strictly,
    YET over `Fin 3` their natural embeddings `p₃, q₃` violate even shortest-slice inclusion:
    `[2, 0, 0, 1, 0] ∈ shortestSlice (Fin 3) p₃` and `[2, 0, 0, 1, 0] ∉ patLang (Fin 3) q₃`! -/
theorem reverse_binarization_fails_fin3 :
    let p₂ : List (Sym Bool) :=
      [Sym.var 0, Sym.var 1, Sym.const false, Sym.const true, Sym.var 2]
    let q₂ : List (Sym Bool) := [Sym.var 0, Sym.var 1, Sym.var 0, Sym.var 2]
    let p₃ := embedBoolPat (0 : Fin 3) 1 p₂
    let q₃ := embedBoolPat (0 : Fin 3) 1 q₂
    let w₃ : List (Fin 3) := [2, 0, 0, 1, 0]
    patLang Bool p₂ ⊂ patLang Bool q₂ ∧
    w₃ ∈ shortestSlice (Fin 3) p₃ ∧
    w₃ ∉ patLang (Fin 3) q₃ := by
  dsimp only
  refine ⟨binary_casesplit_nonmorphic_strict_inclusion.1, ?_, ?_⟩
  · refine ⟨⟨unitSubst (fun i => if i = 0 then (2 : Fin 3) else 0), rfl⟩, rfl⟩
  · rintro ⟨h, hh⟩
    simp only [embedBoolPat, List.map, embedBoolSym, evalPat, evalSym, List.append_nil] at hh
    cases hv0 : h.toFun 0 with
    | nil => exact h.nonempty 0 hv0
    | cons c t0 =>
        rw [hv0] at hh
        simp only [List.cons_append, List.cons.injEq] at hh
        rcases hh with ⟨rfl, htail⟩
        have hmem2 : (2 : Fin 3) ∈ t0 ++ (h.toFun 1 ++ (2 :: (t0 ++ h.toFun 2))) := by simp
        rw [htail] at hmem2
        simp at hmem2

/-! ### 3. Bidirectional Adjacent-Singleton Compression at `Δ = |p| - |q| = 1` -/

/-- **Exact One-Step Cylinder Theorem on `q` (`mem_oneStepSlice_adj_singleton_iff`)**:
    If `q = q₁ ++ [Sym.var za, Sym.var zb] ++ q₂` where `za ≠ zb` and neither `za` nor `zb`
    occurs in `q₁` or `q₂`, then for `q' := q₁ ++ [Sym.var za] ++ q₂` and every word `w : List α`
    of length `q.length + 1`,
    `w ∈ oneStepSlice α q ↔ deleteIdx (q₁.length + 1) w ∈ oneStepSlice α q'`. -/
theorem mem_oneStepSlice_adj_singleton_iff {α : Type}
    {q₁ q₂ : List (Sym α)} {za zb : Nat}
    (hz_ne : za ≠ zb)
    (hza1 : za ∉ patVars q₁) (hza2 : za ∉ patVars q₂)
    (hzb1 : zb ∉ patVars q₁) (hzb2 : zb ∉ patVars q₂)
    {w : List α} (hw_len : w.length = (q₁ ++ [Sym.var za, Sym.var zb] ++ q₂).length + 1) :
    w ∈ oneStepSlice α (q₁ ++ [Sym.var za, Sym.var zb] ++ q₂) ↔
      deleteIdx (q₁.length + 1) w ∈ oneStepSlice α (q₁ ++ [Sym.var za] ++ q₂) := by
  have hq_len : (q₁ ++ [Sym.var za, Sym.var zb] ++ q₂).length = q₁.length + 2 + q₂.length := by
    simp <;> omega
  have hq'_len : (q₁ ++ [Sym.var za] ++ q₂).length = q₁.length + 1 + q₂.length := by
    simp <;> omega
  have hdel_len : (deleteIdx (q₁.length + 1) w).length = (q₁ ++ [Sym.var za] ++ q₂).length + 1 := by
    have hk_lt : q₁.length + 1 < w.length := by omega
    have hdl := deleteIdx_length (q₁.length + 1) w hk_lt
    omega
  rw [hq_len] at hw_len
  constructor
  · rintro ⟨⟨h, rfl⟩, _⟩
    refine ⟨?_, hdel_len⟩
    have heval : evalPat h (q₁ ++ [Sym.var za, Sym.var zb] ++ q₂) =
        evalPat h q₁ ++ h.toFun za ++ h.toFun zb ++ evalPat h q₂ := by
      simp [evalPat_append, evalPat, evalSym, List.append_assoc]
    have htot : (evalPat h q₁).length + (h.toFun za).length + (h.toFun zb).length +
        (evalPat h q₂).length = q₁.length + 3 + q₂.length := by
      have hl := hw_len; rw [heval] at hl
      simp only [List.length_append] at hl; omega
    have hge1 := evalPat_length_ge h q₁
    have hge2 := evalPat_length_ge h q₂
    have hga : 1 ≤ (h.toFun za).length := List.length_pos_iff.mpr (h.nonempty za)
    have hgb : 1 ≤ (h.toFun zb).length := List.length_pos_iff.mpr (h.nonempty zb)
    by_cases h1_gt : q₁.length + 1 ≤ (evalPat h q₁).length
    · rcases list_len_eq_one (l := h.toFun za) (by omega) with ⟨ca, hca⟩
      rcases list_len_eq_one (l := h.toFun zb) (by omega) with ⟨cb, hcb⟩
      let h' : GroundSubst α :=
        { toFun := fun u => if u = za then [cb] else h.toFun u
          nonempty := fun u => by split_ifs <;> simp [h.nonempty u] }
      refine ⟨h', ?_⟩
      have hc1 : evalPat h' q₁ = evalPat h q₁ :=
        evalPat_congr_on_vars (fun u hu => by
          have hun : u ≠ za := fun heq => hza1 (heq ▸ hu); simp [h', hun])
      have hc2 : evalPat h' q₂ = evalPat h q₂ :=
        evalPat_congr_on_vars (fun u hu => by
          have hun : u ≠ za := fun heq => hza2 (heq ▸ hu); simp [h', hun])
      rw [heval, hca, hcb]
      have hidx : q₁.length + 1 = (evalPat h q₁).length + 0 := by omega
      have hassoc : evalPat h q₁ ++ [ca] ++ [cb] ++ evalPat h q₂ =
          evalPat h q₁ ++ (ca :: ([cb] ++ evalPat h q₂)) := by simp [List.append_assoc]
      rw [hassoc, hidx, deleteIdx_append_add]
      simp [deleteIdx, evalPat_append, evalPat, evalSym, hc1, hc2, h', List.append_assoc]
    · have hl1 : (evalPat h q₁).length = q₁.length := by omega
      have hidx : q₁.length + 1 = (evalPat h q₁).length + 1 := by omega
      by_cases ha2 : (h.toFun za).length = 2
      · rcases list_len_eq_two ha2 with ⟨c₁, c₂, hca⟩
        rcases list_len_eq_one (l := h.toFun zb) (by omega) with ⟨cb, hcb⟩
        let h' : GroundSubst α :=
          { toFun := fun u => if u = za then [c₁, cb] else h.toFun u
            nonempty := fun u => by split_ifs <;> simp [h.nonempty u] }
        refine ⟨h', ?_⟩
        have hc1 : evalPat h' q₁ = evalPat h q₁ :=
          evalPat_congr_on_vars (fun u hu => by
            have hun : u ≠ za := fun heq => hza1 (heq ▸ hu); simp [h', hun])
        have hc2 : evalPat h' q₂ = evalPat h q₂ :=
          evalPat_congr_on_vars (fun u hu => by
            have hun : u ≠ za := fun heq => hza2 (heq ▸ hu); simp [h', hun])
        rw [heval, hca, hcb]
        have hassoc : evalPat h q₁ ++ [c₁, c₂] ++ [cb] ++ evalPat h q₂ =
            evalPat h q₁ ++ (c₁ :: c₂ :: ([cb] ++ evalPat h q₂)) := by simp [List.append_assoc]
        rw [hassoc, hidx, deleteIdx_append_add]
        simp [deleteIdx, evalPat_append, evalPat, evalSym, hc1, hc2, h', List.append_assoc]
      · rcases list_len_eq_one (l := h.toFun za) (by omega) with ⟨ca, hca⟩
        by_cases hb2 : (h.toFun zb).length = 2
        · rcases list_len_eq_two hb2 with ⟨c₁, c₂, hcb⟩
          let h' : GroundSubst α :=
            { toFun := fun u => if u = za then [ca, c₂] else h.toFun u
              nonempty := fun u => by split_ifs <;> simp [h.nonempty u] }
          refine ⟨h', ?_⟩
          have hc1 : evalPat h' q₁ = evalPat h q₁ :=
            evalPat_congr_on_vars (fun u hu => by
              have hun : u ≠ za := fun heq => hza1 (heq ▸ hu); simp [h', hun])
          have hc2 : evalPat h' q₂ = evalPat h q₂ :=
            evalPat_congr_on_vars (fun u hu => by
              have hun : u ≠ za := fun heq => hza2 (heq ▸ hu); simp [h', hun])
          rw [heval, hca, hcb]
          have hassoc : evalPat h q₁ ++ [ca] ++ [c₁, c₂] ++ evalPat h q₂ =
              evalPat h q₁ ++ (ca :: c₁ :: ([c₂] ++ evalPat h q₂)) := by simp [List.append_assoc]
          rw [hassoc, hidx, deleteIdx_append_add]
          simp [deleteIdx, evalPat_append, evalPat, evalSym, hc1, hc2, h', List.append_assoc]
        · rcases list_len_eq_one (l := h.toFun zb) (by omega) with ⟨cb, hcb⟩
          refine ⟨h, ?_⟩
          rw [heval, hca, hcb]
          have hassoc : evalPat h q₁ ++ [ca] ++ [cb] ++ evalPat h q₂ =
              evalPat h q₁ ++ (ca :: cb :: evalPat h q₂) := by simp [List.append_assoc]
          rw [hassoc, hidx, deleteIdx_append_add]
          simp [deleteIdx, evalPat_append, evalPat, evalSym, hca, List.append_assoc]
  · rintro ⟨⟨h', hh'⟩, _⟩
    refine ⟨?_, by simpa only [hq_len] using hw_len⟩
    have hk_lt : q₁.length + 1 < w.length := by omega
    rcases split_at_index (q₁.length + 1) w hk_lt with ⟨wL, d, wR, hwL_len, hw_eq, hdel_eq⟩
    rw [hdel_eq] at hh'
    have heval' : evalPat h' (q₁ ++ [Sym.var za] ++ q₂) =
        evalPat h' q₁ ++ h'.toFun za ++ evalPat h' q₂ := by
      simp [evalPat_append, evalPat, evalSym, List.append_assoc]
    rw [heval'] at hh'
    have htot' : (evalPat h' q₁).length + (h'.toFun za).length + (evalPat h' q₂).length =
        q₁.length + 2 + q₂.length := by
      have hl := congrArg List.length hh'
      have hlr : (wL ++ wR).length = q₁.length + 2 + q₂.length := by
        have hwl := congrArg List.length hw_eq
        simp only [List.length_append, List.length_singleton] at hwl ⊢; omega
      simp only [List.length_append] at hl hlr; omega
    have hge1 := evalPat_length_ge h' q₁
    have hge2 := evalPat_length_ge h' q₂
    have hga : 1 ≤ (h'.toFun za).length := List.length_pos_iff.mpr (h'.nonempty za)
    by_cases h1_gt : q₁.length + 1 ≤ (evalPat h' q₁).length
    · have hl1 : (evalPat h' q₁).length = wL.length := by omega
      rcases list_len_eq_one (l := h'.toFun za) (by omega) with ⟨c, hc⟩
      rw [hc] at hh'
      have hassoc : evalPat h' q₁ ++ [c] ++ evalPat h' q₂ =
          evalPat h' q₁ ++ ([c] ++ evalPat h' q₂) := by simp [List.append_assoc]
      rw [hassoc] at hh'
      rcases append_eq_of_len_eq hl1 hh' with ⟨hu_eq, hv_eq⟩
      let h : GroundSubst α :=
        { toFun := fun u => if u = za then [d] else if u = zb then [c] else h'.toFun u
          nonempty := fun u => by split_ifs <;> simp [h'.nonempty u] }
      refine ⟨h, ?_⟩
      have hc1 : evalPat h q₁ = evalPat h' q₁ :=
        evalPat_congr_on_vars (fun u hu => by
          have h1 : u ≠ za := fun e => hza1 (e ▸ hu)
          have h2 : u ≠ zb := fun e => hzb1 (e ▸ hu)
          simp [h, h1, h2])
      have hc2 : evalPat h q₂ = evalPat h' q₂ :=
        evalPat_congr_on_vars (fun u hu => by
          have h1 : u ≠ za := fun e => hza2 (e ▸ hu)
          have h2 : u ≠ zb := fun e => hzb2 (e ▸ hu)
          simp [h, h1, h2])
      have hba : zb ≠ za := Ne.symm hz_ne
      simp only [evalPat_append, evalPat, evalSym, hc1, hc2, h, hba, ↓reduceIte,
        List.append_nil]
      rw [hu_eq, hw_eq]
      have hfin : wL ++ ([d] ++ ([c] ++ evalPat h' q₂)) = wL ++ [d] ++ wR := by
        rw [hv_eq]; simp [List.append_assoc]
      simpa [List.append_assoc] using hfin
    · have hl1 : (evalPat h' q₁).length = q₁.length := by omega
      by_cases ha2 : (h'.toFun za).length = 2
      · rcases list_len_eq_two ha2 with ⟨c₁, c₂, hc⟩
        rw [hc] at hh'
        have hassoc : evalPat h' q₁ ++ [c₁, c₂] ++ evalPat h' q₂ =
            (evalPat h' q₁ ++ [c₁]) ++ ([c₂] ++ evalPat h' q₂) := by simp [List.append_assoc]
        rw [hassoc] at hh'
        rcases append_eq_of_len_eq (by simp [hl1, hwL_len]) hh' with ⟨hu_eq, hv_eq⟩
        let h : GroundSubst α :=
          { toFun := fun u => if u = za then [c₁, d] else if u = zb then [c₂] else h'.toFun u
            nonempty := fun u => by split_ifs <;> simp [h'.nonempty u] }
        refine ⟨h, ?_⟩
        have hc1 : evalPat h q₁ = evalPat h' q₁ :=
          evalPat_congr_on_vars (fun u hu => by
            have h1 : u ≠ za := fun e => hza1 (e ▸ hu)
            have h2 : u ≠ zb := fun e => hzb1 (e ▸ hu)
            simp [h, h1, h2])
        have hc2 : evalPat h q₂ = evalPat h' q₂ :=
          evalPat_congr_on_vars (fun u hu => by
            have h1 : u ≠ za := fun e => hza2 (e ▸ hu)
            have h2 : u ≠ zb := fun e => hzb2 (e ▸ hu)
            simp [h, h1, h2])
        have hba : zb ≠ za := Ne.symm hz_ne
        simp only [evalPat_append, evalPat, evalSym, hc1, hc2, h, hba, ↓reduceIte,
          List.append_nil]
        have hfin : evalPat h' q₁ ++ [c₁, d] ++ [c₂] ++ evalPat h' q₂ =
            (evalPat h' q₁ ++ [c₁]) ++ [d] ++ ([c₂] ++ evalPat h' q₂) := by
          simp [List.append_assoc]
        rw [hw_eq, ← hu_eq, ← hv_eq]
        simpa [List.append_assoc] using hfin
      · rcases list_len_eq_one (l := h'.toFun za) (by omega) with ⟨c, hc⟩
        rw [hc] at hh'
        have hassoc : evalPat h' q₁ ++ [c] ++ evalPat h' q₂ =
            (evalPat h' q₁ ++ [c]) ++ evalPat h' q₂ := by simp [List.append_assoc]
        rw [hassoc] at hh'
        rcases append_eq_of_len_eq (by simp [hl1, hwL_len]) hh' with ⟨hu_eq, hv_eq⟩
        let h : GroundSubst α :=
          { toFun := fun u => if u = za then [c] else if u = zb then [d] else h'.toFun u
            nonempty := fun u => by split_ifs <;> simp [h'.nonempty u] }
        refine ⟨h, ?_⟩
        have hc1 : evalPat h q₁ = evalPat h' q₁ :=
          evalPat_congr_on_vars (fun u hu => by
            have h1 : u ≠ za := fun e => hza1 (e ▸ hu)
            have h2 : u ≠ zb := fun e => hzb1 (e ▸ hu)
            simp [h, h1, h2])
        have hc2 : evalPat h q₂ = evalPat h' q₂ :=
          evalPat_congr_on_vars (fun u hu => by
            have h1 : u ≠ za := fun e => hza2 (e ▸ hu)
            have h2 : u ≠ zb := fun e => hzb2 (e ▸ hu)
            simp [h, h1, h2])
        have hba : zb ≠ za := Ne.symm hz_ne
        simp only [evalPat_append, evalPat, evalSym, hc1, hc2, h, hba, ↓reduceIte,
          List.append_nil]
        rw [hw_eq, ← hu_eq, ← hv_eq]
        simp [List.append_assoc]

theorem deleteIdx_mem_shortestSlice {α : Type} (a0 : α) {p : List (Sym α)} {k : Nat}
    {w : List α} (hw : w ∈ shortestSlice α p) :
    deleteIdx k w ∈ shortestSlice α (deleteIdx k p) := by
  rw [mem_shortestSlice_iff_unit a0] at hw ⊢
  rcases hw with ⟨f, rfl⟩
  exact ⟨f, (deleteIdx_map (evalUnitSym f) k p).symm⟩

theorem exists_mem_shortestSlice_deleteIdx {α : Type} (a0 : α) (p : List (Sym α)) (k : Nat)
    {w' : List α} (hw' : w' ∈ shortestSlice α (deleteIdx k p)) :
    ∃ w ∈ shortestSlice α p, deleteIdx k w = w' := by
  rw [mem_shortestSlice_iff_unit a0] at hw'
  rcases hw' with ⟨f, rfl⟩
  refine ⟨p.map (evalUnitSym f), ?_, deleteIdx_map (evalUnitSym f) k p⟩
  rw [mem_shortestSlice_iff_unit a0]
  exact ⟨f, rfl⟩

/-- **Bidirectional Shortest-Slice Compression Equivalence (`adj_singleton_shortestSlice_sub_iff`)**. -/
theorem adj_singleton_shortestSlice_sub_iff {α : Type} (a0 : α)
    {p q₁ q₂ : List (Sym α)} {za zb : Nat}
    (hz_ne : za ≠ zb)
    (hza1 : za ∉ patVars q₁) (hza2 : za ∉ patVars q₂)
    (hzb1 : zb ∉ patVars q₁) (hzb2 : zb ∉ patVars q₂)
    (hlen : p.length = (q₁ ++ [Sym.var za, Sym.var zb] ++ q₂).length + 1) :
    shortestSlice α p ⊆ oneStepSlice α (q₁ ++ [Sym.var za, Sym.var zb] ++ q₂) ↔
      shortestSlice α (deleteIdx (q₁.length + 1) p) ⊆
        oneStepSlice α (q₁ ++ [Sym.var za] ++ q₂) := by
  constructor
  · intro hsub w' hw'
    rcases exists_mem_shortestSlice_deleteIdx a0 p (q₁.length + 1) hw' with ⟨w, hw, rfl⟩
    have hw_len : w.length = (q₁ ++ [Sym.var za, Sym.var zb] ++ q₂).length + 1 :=
      hw.2.trans hlen
    exact (mem_oneStepSlice_adj_singleton_iff hz_ne hza1 hza2 hzb1 hzb2 hw_len).mp (hsub hw)
  · intro hsub' w hw
    have hw_len : w.length = (q₁ ++ [Sym.var za, Sym.var zb] ++ q₂).length + 1 :=
      hw.2.trans hlen
    have hw'_mem : deleteIdx (q₁.length + 1) w ∈ shortestSlice α (deleteIdx (q₁.length + 1) p) :=
      deleteIdx_mem_shortestSlice a0 hw
    exact (mem_oneStepSlice_adj_singleton_iff hz_ne hza1 hza2 hzb1 hzb2 hw_len).mpr (hsub' hw'_mem)

theorem excess_adj_singleton_compress {α : Type} {q₁ q₂ : List (Sym α)} {za zb : Nat}
    (hz_ne : za ≠ zb)
    (hza1 : za ∉ patVars q₁) (hza2 : za ∉ patVars q₂)
    (hzb1 : zb ∉ patVars q₁) (hzb2 : zb ∉ patVars q₂) :
    excess (q₁ ++ [Sym.var za] ++ q₂) =
      excess (q₁ ++ [Sym.var za, Sym.var zb] ++ q₂) := by
  unfold excess
  have h1 : patVars (q₁ ++ [Sym.var za] ++ q₂) = insert za (patVars q₁ ∪ patVars q₂) := by
    simp [patVars_append, patVars] <;> ext x <;> simp [or_left_comm, or_assoc]
  have h2 : patVars (q₁ ++ [Sym.var za, Sym.var zb] ++ q₂) =
      insert za (insert zb (patVars q₁ ∪ patVars q₂)) := by
    simp [patVars_append, patVars] <;> ext x <;> simp [or_left_comm, or_assoc]
  have hza_not : za ∉ patVars q₁ ∪ patVars q₂ := by simp [hza1, hza2]
  have hzb_not : zb ∉ patVars q₁ ∪ patVars q₂ := by simp [hzb1, hzb2]
  have hza_not2 : za ∉ insert zb (patVars q₁ ∪ patVars q₂) := by simp [hz_ne, hza1, hza2]
  rw [h1, h2, Finset.card_insert_of_notMem hza_not,
      Finset.card_insert_of_notMem hza_not2, Finset.card_insert_of_notMem hzb_not]
  have hc := patVars_card_le_length (q₁ ++ q₂)
  rw [patVars_append, List.length_append] at hc
  simp <;> omega

theorem excess_deleteIdx_le {α : Type} :
    ∀ (k : Nat) (p : List (Sym α)), k < p.length → excess (deleteIdx k p) ≤ excess p := by
  intro k p hk
  rcases split_at_index k p hk with ⟨pre, d, suf, _, hp_eq, hdel_eq⟩
  rw [hdel_eq, hp_eq]
  unfold excess
  cases d with
  | const c =>
      have hpv : patVars (pre ++ [Sym.const c] ++ suf) = patVars (pre ++ suf) := by
        simp [patVars_append, patVars]
      rw [hpv]
      have hc := patVars_card_le_length (pre ++ suf)
      simp <;> omega
  | var v =>
      have hpv : patVars (pre ++ [Sym.var v] ++ suf) = insert v (patVars (pre ++ suf)) := by
        simp [patVars_append, patVars] <;> ext x <;> simp [or_left_comm, or_assoc]
      rw [hpv]
      have hcard_le : (insert v (patVars (pre ++ suf))).card ≤ (patVars (pre ++ suf)).card + 1 :=
        Finset.card_insert_le v _
      have hcard_ge : (patVars (pre ++ suf)).card ≤ (insert v (patVars (pre ++ suf))).card :=
        Finset.card_le_card (Finset.subset_insert v _)
      have hc := patVars_card_le_length (pre ++ suf)
      simp <;> omega

theorem excess_insert_fresh_singleton {α : Type} (pre suf : List (Sym α)) {v : Nat}
    (hv : v ∉ patVars (pre ++ suf)) :
    excess (pre ++ [Sym.var v] ++ suf) = excess (pre ++ suf) := by
  unfold excess
  have hpv : patVars (pre ++ [Sym.var v] ++ suf) = insert v (patVars (pre ++ suf)) := by
    simp [patVars_append, patVars] <;> ext x <;> simp [or_left_comm, or_assoc]
  rw [hpv, Finset.card_insert_of_notMem hv]
  have hc := patVars_card_le_length (pre ++ suf)
  simp [List.length_append] at hc ⊢; omega

theorem excess_insert_const {α : Type} (pre suf : List (Sym α)) (c : α) :
    excess (pre ++ [Sym.const c] ++ suf) = excess (pre ++ suf) + 1 := by
  unfold excess
  have hpv : patVars (pre ++ [Sym.const c] ++ suf) = patVars (pre ++ suf) := by
    simp [patVars_append, patVars]
  rw [hpv]
  have hc := patVars_card_le_length (pre ++ suf)
  simp [List.length_append] at hc ⊢; omega

/-! ### 4. Sharp Compressed Length Bound `|q| ≤ 4 E(q) + 1` (`|p| ≤ 4 E(q) + 2`) & Full Reduction -/

def isSingTok {α : Type} (q : List (Sym α)) : Sym α → Bool
  | Sym.const _ => false
  | Sym.var x   => decide (varCount x q = 1)

def countTrue {β : Type} (pred : β → Bool) : List β → Nat
  | [] => 0
  | x :: xs => (if pred x = true then 1 else 0) + countTrue pred xs

def countFalse {β : Type} (pred : β → Bool) : List β → Nat
  | [] => 0
  | x :: xs => (if pred x = false then 1 else 0) + countFalse pred xs

theorem countTrue_add_countFalse {β : Type} (pred : β → Bool) :
    ∀ l : List β, countTrue pred l + countFalse pred l = l.length
  | [] => rfl
  | x :: xs => by
      have ih := countTrue_add_countFalse pred xs
      cases hx : pred x <;> simp [countTrue, countFalse, hx] <;> omega

def noAdjTrue {β : Type} (pred : β → Bool) : List β → Prop
  | [] => True
  | [_] => True
  | a :: b :: rest => (pred a = true → pred b = false) ∧ noAdjTrue pred (b :: rest)

/-- A pattern `q` is singleton-run compressed if no two singleton variables of `q` are adjacent. -/
def HasNoAdjSingletons {α : Type} (q : List (Sym α)) : Prop :=
  noAdjTrue (isSingTok q) q

theorem noAdjTrue_countTrue_le {β : Type} (pred : β → Bool) :
    ∀ l : List β, noAdjTrue pred l → countTrue pred l ≤ countFalse pred l + 1
  | [], _ => by simp [countTrue, countFalse]
  | [a], _ => by cases hx : pred a <;> simp [countTrue, countFalse, hx]
  | a :: b :: rest, ⟨hab, htail⟩ => by
      cases ha : pred a with
      | false =>
          have ih := noAdjTrue_countTrue_le pred (b :: rest) htail
          cases hb : pred b <;> simp [countTrue,countFalse,ha,hb] at ih ⊢ <;> omega
      | true =>
          have hb : pred b = false := hab ha
          have hrest : noAdjTrue pred rest := by
            cases rest with
            | nil => trivial
            | cons _ _ => exact htail.2
          have ih := noAdjTrue_countTrue_le pred rest hrest
          simp [countTrue,countFalse,ha,hb] <;> omega

def countVarsIn {α : Type} (F : Finset Nat) : List (Sym α) → Nat
  | [] => 0
  | Sym.const _ :: rest => countVarsIn F rest
  | Sym.var x :: rest => (if x ∈ F then 1 else 0) + countVarsIn F rest

theorem countVarsIn_eq_sum {α : Type} (F : Finset Nat) :
    ∀ l : List (Sym α), countVarsIn F l = ∑ x ∈ F, varCount x l
  | [] => by simp [countVarsIn, varCount]
  | Sym.const _ :: rest => by simp [countVarsIn, varCount, countVarsIn_eq_sum F rest]
  | Sym.var y :: rest => by
      simp only [countVarsIn, varCount, countVarsIn_eq_sum F rest, Finset.sum_add_distrib]
      have hite : (∑ x ∈ F, if y = x then 1 else 0) = if y ∈ F then 1 else 0 := by
        simp [Finset.sum_ite_eq]
      rw [hite]

theorem nonSing_count_and_sing_bound {α : Type} (q : List (Sym α)) :
    countTrue (isSingTok q) q = ((patVars q).filter (fun x => varCount x q = 1)).card ∧
    countFalse (isSingTok q) q ≤ 2 * excess q := by
  let S₁ := (patVars q).filter (fun x => varCount x q = 1)
  let S₂ := (patVars q).filter (fun x => 2 ≤ varCount x q)
  have hdisj : Disjoint S₁ S₂ := by
    rw [Finset.disjoint_left]
    intro x hx1 hx2
    have c1 : varCount x q = 1 := (Finset.mem_filter.mp hx1).2
    have c2 : 2 ≤ varCount x q := (Finset.mem_filter.mp hx2).2
    omega
  have hunion : S₁ ∪ S₂ = patVars q := by
    ext x
    simp only [S₁, S₂, Finset.mem_union, Finset.mem_filter]
    constructor
    · rintro (⟨hx, _⟩ | ⟨hx, _⟩) <;> exact hx
    · intro hx
      have hpos := varCount_pos_of_mem_patVars hx
      by_cases h1 : varCount x q = 1
      · exact Or.inl ⟨hx, h1⟩
      · exact Or.inr ⟨hx, by omega⟩
  have hcard_split : (patVars q).card = S₁.card + S₂.card := by
    rw [← hunion, Finset.card_union_of_disjoint hdisj]
  have htrue_eq : ∀ l : List (Sym α),
      (∀ s ∈ l, ∀ x, s = Sym.var x → x ∈ patVars q) →
      countTrue (isSingTok q) l = countVarsIn S₁ l := by
    intro l
    induction l with
    | nil => intros; rfl
    | cons s rest ih =>
        intro hmem
        have ih' := ih (fun s' hs' x hx => hmem s' (List.Mem.tail _ hs') x hx)
        cases s with
        | const _ => simp [countTrue, isSingTok, countVarsIn, ih']
        | var x =>
            have hxq : x ∈ patVars q := hmem (Sym.var x) (List.Mem.head _) x rfl
            have hiff : (isSingTok q (Sym.var x) = true) ↔ (x ∈ S₁) := by
              simp [isSingTok, S₁, hxq]
            by_cases hc : x ∈ S₁
            · have ht : isSingTok q (Sym.var x) = true := hiff.mpr hc
              simp [countTrue, countVarsIn, hc, ht, ih']
            · have hf : isSingTok q (Sym.var x) ≠ true := fun h => hc (hiff.mp h)
              simp [countTrue, countVarsIn, hc, hf, ih']
  have htrue_S1 : countTrue (isSingTok q) q = S₁.card := by
    rw [htrue_eq q (fun s hs x hx => by subst hx; exact (mem_patVars_iff x q).mpr hs),
        countVarsIn_eq_sum]
    have hsum1 : ∑ x ∈ S₁, varCount x q = ∑ _x ∈ S₁, 1 :=
      Finset.sum_congr rfl (fun x hx => (Finset.mem_filter.mp hx).2)
    rw [hsum1]; simp
  have hS2_lb : 2 * S₂.card ≤ countVarsIn S₂ q := by
    rw [countVarsIn_eq_sum]
    have hle : ∑ _x ∈ S₂, 2 ≤ ∑ x ∈ S₂, varCount x q :=
      Finset.sum_le_sum (fun x hx => (Finset.mem_filter.mp hx).2)
    have hmul : (∑ _x ∈ S₂, 2) = 2 * S₂.card := by simp [Nat.mul_comm]
    omega
  have hS2_ub : ∀ l : List (Sym α), countVarsIn S₂ l ≤ countFalse (isSingTok q) l := by
    intro l
    induction l with
    | nil => simp [countVarsIn, countFalse]
    | cons s rest ih =>
        cases s with
        | const _ =>
            simp only [countVarsIn, countFalse, isSingTok]
            omega
        | var x =>
            by_cases hx2 : x ∈ S₂
            · have hc2 : 2 ≤ varCount x q := (Finset.mem_filter.mp hx2).2
              have hf : isSingTok q (Sym.var x) = false := by
                simp [isSingTok]; omega
              simp only [countVarsIn, countFalse, hx2, hf, ↓reduceIte]; omega
            · simp only [countVarsIn, countFalse, hx2, ↓reduceIte]; omega
  have hS2_false : 2 * S₂.card ≤ countFalse (isSingTok q) q :=
    Nat.le_trans hS2_lb (hS2_ub q)
  have htot := countTrue_add_countFalse (isSingTok q) q
  refine ⟨htrue_S1, ?_⟩
  unfold excess
  omega

/-- **Sharp Compressed Length Bound (`|q| ≤ 4 E(q) + 1`)**. -/
theorem compressed_length_le_four_excess_add_one {α : Type} {q : List (Sym α)}
    (hcomp : HasNoAdjSingletons q) :
    countTrue (isSingTok q) q ≤ 2 * excess q + 1 ∧ q.length ≤ 4 * excess q + 1 := by
  have hadj := noAdjTrue_countTrue_le (isSingTok q) q hcomp
  have hns := (nonSing_count_and_sing_bound q).2
  have htot := countTrue_add_countFalse (isSingTok q) q
  omega

theorem compressed_target_length_le_four_excess_add_two {α : Type} {p q : List (Sym α)}
    (hcomp : HasNoAdjSingletons q) (hlen : p.length = q.length + 1) :
    p.length ≤ 4 * excess q + 2 := by
  have hq := (compressed_length_le_four_excess_add_one hcomp).2
  omega

theorem compressed_target_le_10_of_excess_2 {α : Type} {p q : List (Sym α)}
    (hcomp : HasNoAdjSingletons q) (hex : excess q = 2) (hlen : p.length = q.length + 1) :
    p.length ≤ 10 := by
  have h := compressed_target_length_le_four_excess_add_two hcomp hlen
  omega

theorem compressed_target_le_14_of_excess_3 {α : Type} {p q : List (Sym α)}
    (hcomp : HasNoAdjSingletons q) (hex : excess q = 3) (hlen : p.length = q.length + 1) :
    p.length ≤ 14 := by
  have h := compressed_target_length_le_four_excess_add_two hcomp hlen
  omega

theorem split_of_not_hasNoAdjSingletons {α : Type} {q : List (Sym α)}
    (hnot : ¬ HasNoAdjSingletons q) :
    ∃ (q₁ q₂ : List (Sym α)) (za zb : Nat),
      q = q₁ ++ [Sym.var za, Sym.var zb] ++ q₂ ∧
      za ≠ zb ∧
      za ∉ patVars q₁ ∧ za ∉ patVars q₂ ∧
      zb ∉ patVars q₁ ∧ zb ∉ patVars q₂ := by
  have hfind : ∀ (pre rem : List (Sym α)),
      q = pre ++ rem → ¬ noAdjTrue (isSingTok q) rem →
      ∃ q₁ q₂ s₁ s₂, q = q₁ ++ [s₁, s₂] ++ q₂ ∧
        isSingTok q s₁ = true ∧ isSingTok q s₂ = true := by
    intro pre rem
    induction rem generalizing pre with
    | nil => intro _ hn; exact absurd trivial hn
    | cons a tail ih =>
        cases tail with
        | nil => intro _ hn; exact absurd trivial hn
        | cons b rest =>
            intro hq_eq hn
            dsimp [noAdjTrue] at hn
            by_cases hab : isSingTok q a = true ∧ isSingTok q b = true
            · exact ⟨pre, rest, a, b, by rw [hq_eq]; simp [List.append_assoc], hab.1, hab.2⟩
            · have himp : isSingTok q a = true → isSingTok q b = false := by
                intro ha
                cases hb : isSingTok q b with
                | false => rfl
                | true => exact absurd ⟨ha, hb⟩ hab
              have hn_tail : ¬ noAdjTrue (isSingTok q) (b :: rest) :=
                fun ht => hn ⟨himp, ht⟩
              exact ih (pre ++ [a]) (by rw [hq_eq]; simp [List.append_assoc]) hn_tail
  rcases hfind [] q rfl hnot with ⟨q₁, q₂, s₁, s₂, hq_eq, hs1, hs2⟩
  cases s₁ with
  | const _ => simp [isSingTok] at hs1
  | var za =>
      cases s₂ with
      | const _ => simp [isSingTok] at hs2
      | var zb =>
          simp only [isSingTok, decide_eq_true_eq] at hs1 hs2
          have hvc_app : ∀ (x : Nat) (l₁ l₂ : List (Sym α)),
              varCount x (l₁ ++ l₂) = varCount x l₁ + varCount x l₂ := by
            intro x l₁ l₂
            induction l₁ with
            | nil => simp [varCount]
            | cons s r ihr => cases s <;> simp [varCount, ihr] <;> omega
          have hva := hs1
          rw [hq_eq, hvc_app, hvc_app] at hva
          simp only [varCount, ↓reduceIte] at hva
          have hvb := hs2
          rw [hq_eq, hvc_app, hvc_app] at hvb
          simp only [varCount, ↓reduceIte] at hvb
          have hz_ne : za ≠ zb := by
            intro heq; subst heq; simp at hva; omega
          have hza1 : za ∉ patVars q₁ := fun hm => by
            have hp := varCount_pos_of_mem_patVars hm; omega
          have hza2 : za ∉ patVars q₂ := fun hm => by
            have hp := varCount_pos_of_mem_patVars hm; omega
          have hzb1 : zb ∉ patVars q₁ := fun hm => by
            have hp := varCount_pos_of_mem_patVars hm; omega
          have hzb2 : zb ∉ patVars q₂ := fun hm => by
            have hp := varCount_pos_of_mem_patVars hm; omega
          exact ⟨q₁, q₂, za, zb, hq_eq, hz_ne, hza1, hza2, hzb1, hzb2⟩

/-- **Theorem N6 (Full Iterative Binarization + Singleton-Run Compression Reduction)**. -/
theorem exists_compressed_delta_one_reduction {α : Type} [DecidableEq α] {a0 a1 : α}
    (hne : a0 ≠ a1) {p q : List (Sym α)}
    (hlen : p.length = q.length + 1)
    (hsub : shortestSlice α p ⊆ oneStepSlice α q) :
    ∃ p₀ q₀ : List (Sym Bool),
      p₀.length = q₀.length + 1 ∧
      HasNoAdjSingletons q₀ ∧
      excess q₀ = excess q ∧
      excess p₀ ≤ excess p ∧
      q₀.length ≤ 4 * excess q₀ + 1 ∧
      p₀.length ≤ 4 * excess q₀ + 2 ∧
      shortestSlice Bool p₀ ⊆ oneStepSlice Bool q₀ := by
  let pb := binarizePat a0 p
  let qb := binarizePat a0 q
  have hsub_b : shortestSlice Bool pb ⊆ oneStepSlice Bool qb :=
    shortestSlice_binarizePat_sub_oneStepSlice hne hlen hsub
  have hlen_b : pb.length = qb.length + 1 := by simp [pb, qb, hlen]
  have hcomp_loop : ∀ (M : Nat) (p₁ q₁ : List (Sym Bool)),
      q₁.length ≤ M →
      p₁.length = q₁.length + 1 →
      shortestSlice Bool p₁ ⊆ oneStepSlice Bool q₁ →
      ∃ p₀ q₀ : List (Sym Bool),
        p₀.length = q₀.length + 1 ∧
        HasNoAdjSingletons q₀ ∧
        excess q₀ = excess q₁ ∧
        excess p₀ ≤ excess p₁ ∧
        shortestSlice Bool p₀ ⊆ oneStepSlice Bool q₀ := by
    intro M
    induction M with
    | zero =>
        intro p₁ q₁ hq0 hp1 hsub1
        have hnil : q₁ = [] := List.length_eq_zero_iff.mp (by omega)
        subst hnil
        exact ⟨p₁, [], hp1, trivial, rfl, Nat.le_refl _, hsub1⟩
    | succ M' ih =>
        intro p₁ q₁ hqM hp1 hsub1
        by_cases hcomp : HasNoAdjSingletons q₁
        · exact ⟨p₁, q₁, hp1, hcomp, rfl, Nat.le_refl _, hsub1⟩
        · rcases split_of_not_hasNoAdjSingletons hcomp with
            ⟨qL, qR, za, zb, hq_split, hz_ne, hza1, hza2, hzb1, hzb2⟩
          let q' := qL ++ [Sym.var za] ++ qR
          let p' := deleteIdx (qL.length + 1) p₁
          have hsub' : shortestSlice Bool p' ⊆ oneStepSlice Bool q' :=
            (adj_singleton_shortestSlice_sub_iff false hz_ne hza1 hza2 hzb1 hzb2
              (hq_split ▸ hp1)).mp (hq_split ▸ hsub1)
          have hex_q' : excess q' = excess q₁ := by
            rw [hq_split]
            exact excess_adj_singleton_compress hz_ne hza1 hza2 hzb1 hzb2
          have hk_lt : qL.length + 1 < p₁.length := by
            rw [hp1, hq_split]; simp <;> omega
          have hex_p' : excess p' ≤ excess p₁ := excess_deleteIdx_le _ _ hk_lt
          have hp'_len : p'.length = q'.length + 1 := by
            have hdl := deleteIdx_length (qL.length + 1) p₁ hk_lt
            dsimp [p', q'] at hdl ⊢
            rw [hp1, hq_split] at hdl
            simp at hdl ⊢; omega
          have hq'_le : q'.length ≤ M' := by
            have hlq : q₁.length = qL.length + 2 + qR.length := by rw [hq_split]; simp <;> omega
            dsimp [q']; simp <;> omega
          rcases ih p' q' hq'_le hp'_len hsub' with
            ⟨p₀, q₀, hp0_len, hcomp0, hex_q0, hex_p0, hsub0⟩
          exact ⟨p₀, q₀, hp0_len, hcomp0, hex_q0.trans hex_q',
            Nat.le_trans hex_p0 hex_p', hsub0⟩
  rcases hcomp_loop qb.length pb qb (Nat.le_refl _) hlen_b hsub_b with
    ⟨p₀, q₀, hp0_len, hcomp0, hex_q0, hex_p0, hsub0⟩
  have hqb_ex : excess qb = excess q := excess_binarizePat a0 q
  have hpb_ex : excess pb = excess p := excess_binarizePat a0 p
  refine ⟨p₀, q₀, hp0_len, hcomp0, hex_q0.trans hqb_ex, Nat.le_trans hex_p0 (le_of_eq hpb_ex),
    (compressed_length_le_four_excess_add_one hcomp0).2,
    compressed_target_length_le_four_excess_add_two hcomp0 hp0_len, hsub0⟩

theorem all_length_delta_one_of_compressed_bool_bound {α : Type} [DecidableEq α] {a0 a1 : α}
    (hne : a0 ≠ a1) (K : Nat)
    (hcert : ∀ p₀ q₀ : List (Sym Bool),
      p₀.length = q₀.length + 1 →
      p₀.length ≤ 4 * K + 2 →
      HasNoAdjSingletons q₀ →
      excess q₀ ≤ K →
      excess p₀ < excess q₀ →
      ¬ (shortestSlice Bool p₀ ⊆ oneStepSlice Bool q₀))
    {p q : List (Sym α)} (hlen : p.length = q.length + 1) (hex_q : excess q ≤ K)
    (hstrict : patLang α p ⊂ patLang α q) :
    luoMeasure q < luoMeasure p := by
  by_cases hex_ge : excess q ≤ excess p
  · rw [luoMeasure_eq_length_add_excess q, luoMeasure_eq_length_add_excess p]
    omega
  · have hex_lt : excess p < excess q := by omega
    have hslice : shortestSlice α p ⊆ oneStepSlice α q :=
      shortestSlice_sub_oneStepSlice_of_patLang_sub hlen hstrict.1
    rcases exists_compressed_delta_one_reduction hne hlen hslice with
      ⟨p₀, q₀, hp0_len, hcomp0, hex_q0, hex_p0, _, hp0_ub, hsub0⟩
    have hp0_le_K : p₀.length ≤ 4 * K + 2 := by omega
    exact absurd hsub0 (hcert p₀ q₀ hp0_len hp0_le_K hcomp0 (by omega) (by omega))

/-! ### 5. Theorem N7: Unconditional All-Length Compressed Union-Measure Exclusion (`Δ = 1`) -/

private theorem pow2_pos : ∀ k : Nat, 0 < 2 ^ k
  | 0 => by decide
  | k + 1 => by have ih := pow2_pos k; simp [Nat.pow_succ] <;> omega

private theorem pow2_mono : ∀ {a b : Nat}, a ≤ b → 2 ^ a ≤ 2 ^ b := by
  intro a b hab
  induction b with
  | zero =>
      have ha0 : a = 0 := by omega
      subst ha0; exact Nat.le_refl _
  | succ b' ih =>
      by_cases hab' : a ≤ b'
      · have h1 := ih hab'; simp [Nat.pow_succ] <;> omega
      · have heq : a = b' + 1 := by omega
        subst heq; exact Nat.le_refl _

noncomputable def shortestWordsFinset (p : List (Sym Bool)) : Finset (List Bool) :=
  (Finset.univ : Finset (patVars p → Bool)).image
    (fun f => p.map (evalUnitSym (fun x => if hx : x ∈ patVars p then f ⟨x, hx⟩ else false)))

theorem mem_shortestWordsFinset_iff (p : List (Sym Bool)) (w : List Bool) :
    w ∈ shortestWordsFinset p ↔ w ∈ shortestSlice Bool p := by
  classical
  rw [shortestWordsFinset, Finset.mem_image, mem_shortestSlice_iff_unit false]
  constructor
  · rintro ⟨f, _, rfl⟩
    exact ⟨_, rfl⟩
  · rintro ⟨g, rfl⟩
    refine ⟨fun v => g v.1, Finset.mem_univ _, ?_⟩
    have hcongr : ∀ l : List (Sym Bool), patVars l ⊆ patVars p →
        l.map (evalUnitSym (fun x => if hx : x ∈ patVars p then g x else false)) =
          l.map (evalUnitSym g) := by
      intro l
      induction l with
      | nil => intros; rfl
      | cons s rest ih =>
          intro hsub
          have htail : patVars rest ⊆ patVars p := by
            intro z hz
            apply hsub
            cases s <;> simp [patVars,hz]
          rw [List.map_cons,List.map_cons,ih htail]
          cases s with
          | const c => rfl
          | var x =>
            have hxp : x ∈ patVars p := hsub (by simp [patVars])
            simp [evalUnitSym,hxp]
    exact hcongr p (fun _ h => h)

theorem shortestWordsFinset_card (p : List (Sym Bool)) :
    (shortestWordsFinset p).card = 2 ^ (patVars p).card := by
  classical
  rw [shortestWordsFinset, Finset.card_image_of_injective]
  · simp [Fintype.card_fun, Fintype.card_bool]
  · intro f₁ f₂ heq
    funext ⟨x, hx⟩
    have hmem : Sym.var x ∈ p := (mem_patVars_iff x p).mp hx
    have hscan : ∀ l : List (Sym Bool), Sym.var x ∈ l →
        l.map (evalUnitSym (fun u => if hu : u ∈ patVars p then f₁ ⟨u, hu⟩ else false)) =
          l.map (evalUnitSym (fun u => if hu : u ∈ patVars p then f₂ ⟨u, hu⟩ else false)) →
        f₁ ⟨x, hx⟩ = f₂ ⟨x, hx⟩ := by
      intro l
      induction l with
      | nil => intro hm; cases hm
      | cons s rest ih =>
          intro hm hmap
          simp only [List.map_cons, List.cons.injEq] at hmap
          simp only [List.mem_cons] at hm
          rcases hm with rfl | htail
          · simpa [evalUnitSym, hx] using hmap.1
          · exact ih htail hmap.2
    exact hscan p hmem heq

/-- Dependent-type-free union of all 1-step singleton expansions of `q_full = pre ++ rem`. -/
noncomputable def oneStepUnionAux (q_full : List (Sym Bool)) (fa fb : Nat) :
    List (Sym Bool) → List (Sym Bool) → Finset (List Bool)
  | _, [] => ∅
  | pre, s :: rest =>
      let tailSet := oneStepUnionAux q_full fa fb (pre ++ [s]) rest
      if isSingTok q_full s = true then
        shortestWordsFinset (pre ++ [Sym.var fa, Sym.var fb] ++ rest) ∪ tailSet
      else
        tailSet

theorem subset_oneStepUnionAux (q_full : List (Sym Bool)) (fa fb : Nat) :
    ∀ (pre p₁ p₂ : List (Sym Bool)) (z : Nat),
      isSingTok q_full (Sym.var z) = true →
      shortestWordsFinset (pre ++ p₁ ++ [Sym.var fa, Sym.var fb] ++ p₂) ⊆
        oneStepUnionAux q_full fa fb pre (p₁ ++ [Sym.var z] ++ p₂) := by
  intro pre p₁
  induction p₁ generalizing pre with
  | nil =>
      intro p₂ z hsing
      simp only [List.nil_append, List.singleton_append, oneStepUnionAux, hsing, ↓reduceIte,
        List.append_nil]
      intro w hw
      exact Finset.mem_union_left _ (by simpa [List.append_assoc] using hw)
  | cons a r ih =>
      intro p₂ z hsing
      simp only [List.cons_append, oneStepUnionAux]
      have hsub := ih (pre ++ [a]) p₂ z hsing
      have hassoc : (pre ++ [a]) ++ r ++ [Sym.var fa, Sym.var fb] ++ p₂ =
          pre ++ (a :: r) ++ [Sym.var fa, Sym.var fb] ++ p₂ := by
        simp [List.append_assoc]
      rw [hassoc] at hsub
      split_ifs
      · exact Finset.Subset.trans hsub Finset.subset_union_right
      · exact hsub

theorem oneStepUnionAux_card_le (q_full : List (Sym Bool)) {fa fb : Nat}
    (hfa : fa ∉ patVars q_full) (hfb : fb ∉ patVars q_full) (hfab : fa ≠ fb) :
    ∀ (pre rem : List (Sym Bool)),
      q_full = pre ++ rem →
      (oneStepUnionAux q_full fa fb pre rem).card ≤
        countTrue (isSingTok q_full) rem * 2 ^ ((patVars q_full).card + 1) := by
  intro pre rem
  induction rem generalizing pre with
  | nil =>
      intro _
      simp [oneStepUnionAux, countTrue]
  | cons s rest ih =>
      intro hq_eq
      have hih := ih (pre ++ [s]) (by rw [hq_eq]; simp [List.append_assoc])
      dsimp only [oneStepUnionAux]
      by_cases hsing : isSingTok q_full s = true
      · rw [if_pos hsing]
        cases s with
        | const _ => simp [isSingTok] at hsing
        | var z =>
            have hvcz1 : varCount z q_full = 1 := by
              simpa [isSingTok] using hsing
            have hvc_app : ∀ (u : Nat) (l₁ l₂ : List (Sym Bool)),
                varCount u (l₁ ++ l₂) = varCount u l₁ + varCount u l₂ := by
              intro u l₁ l₂
              induction l₁ with
              | nil => simp [varCount]
              | cons t r ihr => cases t <;> simp [varCount, ihr] <;> omega
            have hv_split := hvcz1
            rw [hq_eq, hvc_app] at hv_split
            simp only [varCount, ↓reduceIte] at hv_split
            have hz_pre : z ∉ patVars pre := fun hm => by
              have hp := varCount_pos_of_mem_patVars hm; omega
            have hz_rest : z ∉ patVars rest := fun hm => by
              have hp := varCount_pos_of_mem_patVars hm; omega
            have hpv_q : patVars q_full = insert z (patVars pre ∪ patVars rest) := by
              rw [hq_eq]; simp [patVars_append, patVars] <;> ext u <;> simp [or_left_comm, or_assoc]
            have hpv_exp : patVars (pre ++ [Sym.var fa, Sym.var fb] ++ rest) =
                insert fa (insert fb (patVars pre ∪ patVars rest)) := by
              simp [patVars_append, patVars] <;> ext u <;> simp [or_left_comm, or_assoc]
            have hfa_not : fa ∉ patVars pre ∪ patVars rest :=
              fun hm => hfa (by rw [hpv_q]; exact Finset.mem_insert_of_mem hm)
            have hfb_not : fb ∉ patVars pre ∪ patVars rest :=
              fun hm => hfb (by rw [hpv_q]; exact Finset.mem_insert_of_mem hm)
            have hz_not : z ∉ patVars pre ∪ patVars rest := by simp [hz_pre, hz_rest]
            have hfa_not2 : fa ∉ insert fb (patVars pre ∪ patVars rest) := by
              simp [hfab, hfa_not]
            have hcard_exp : (patVars (pre ++ [Sym.var fa, Sym.var fb] ++ rest)).card =
                (patVars q_full).card + 1 := by
              rw [hpv_exp, hpv_q, Finset.card_insert_of_notMem hfa_not2,
                  Finset.card_insert_of_notMem hfb_not, Finset.card_insert_of_notMem hz_not]
            have hcu := Finset.card_union_le
              (shortestWordsFinset (pre ++ [Sym.var fa, Sym.var fb] ++ rest))
              (oneStepUnionAux q_full fa fb (pre ++ [Sym.var z]) rest)
            rw [shortestWordsFinset_card, hcard_exp] at hcu
            simp only [countTrue, hsing, ↓reduceIte, Nat.add_mul, Nat.one_mul]
            omega
      · rw [if_neg hsing]
        simp only [countTrue, hsing, ↓reduceIte, Nat.zero_add]
        simpa using hih

theorem oneStepSlice_sub_oneStepUnionAux (q : List (Sym Bool)) {w : List Bool}
    (hw : w ∈ oneStepSlice Bool q) :
    w ∈ oneStepUnionAux q (freshBase q) (freshBase q + 1) [] q := by
  rcases hw with ⟨⟨h, rfl⟩, hlen⟩
  let fa := freshBase q
  let fb := freshBase q + 1
  have hfind : ∀ (pre rem : List (Sym Bool)),
      q = pre ++ rem →
      (evalPat h pre).length = pre.length →
      (evalPat h rem).length = rem.length + 1 →
      ∃ (p₁ p₂ : List (Sym Bool)) (z : Nat) (c₁ c₂ : Bool),
        q = p₁ ++ [Sym.var z] ++ p₂ ∧
        h.toFun z = [c₁, c₂] ∧
        (evalPat h p₁).length = p₁.length ∧
        (evalPat h p₂).length = p₂.length := by
    intro pre rem
    induction rem generalizing pre with
    | nil => intro _ _ hrem; simp [evalPat] at hrem
    | cons s rest ih =>
        intro hq_eq hpre_eq hrem_eq
        simp only [evalPat_cons, List.length_append, List.length_cons] at hrem_eq
        have hs_ge := evalSym_length_pos h s
        have hrest_ge := evalPat_length_ge h rest
        by_cases hs2 : (evalSym h s).length = 2
        · cases s with
          | const c => simp [evalSym] at hs2
          | var z =>
              simp only [evalSym] at hs2 hrem_eq
              rcases list_len_eq_two hs2 with ⟨c₁, c₂, hcz⟩
              refine ⟨pre, rest, z, c₁, c₂, ?_, hcz, hpre_eq, by omega⟩
              rw [hq_eq]; simp [List.append_assoc]
        · have hs1 : (evalSym h s).length = 1 := by omega
          have hpre_next : (evalPat h (pre ++ [s])).length = (pre ++ [s]).length := by
            rw [evalPat_append]; simp [hpre_eq, hs1]
          exact ih (pre ++ [s]) (by rw [hq_eq]; simp [List.append_assoc]) hpre_next (by omega)
  rcases hfind [] q rfl rfl hlen with ⟨p₁, p₂, z, c₁, c₂, hq_split, hhz2, hp1_eq, hp2_eq⟩
  have hp1_ones := (evalPat_length_eq_iff h p₁).mp hp1_eq
  have hp2_ones := (evalPat_length_eq_iff h p₂).mp hp2_eq
  have hz_not1 : z ∉ patVars p₁ := fun hm => by
    have h1 := hp1_ones z hm; rw [hhz2] at h1; simp at h1
  have hz_not2 : z ∉ patVars p₂ := fun hm => by
    have h1 := hp2_ones z hm; rw [hhz2] at h1; simp at h1
  have hvc_app : ∀ (u : Nat) (l₁ l₂ : List (Sym Bool)),
      varCount u (l₁ ++ l₂) = varCount u l₁ + varCount u l₂ := by
    intro u l₁ l₂
    induction l₁ with
    | nil => simp [varCount]
    | cons s r ihr => cases s <;> simp [varCount, ihr] <;> omega
  have hvc_zero : ∀ l : List (Sym Bool), z ∉ patVars l → varCount z l = 0 := by
    intro l
    induction l with
    | nil => intros; rfl
    | cons s r ihr =>
        intro hnot
        cases s with
        | const _ => simp [varCount]; exact ihr (by simpa [patVars] using hnot)
        | var y =>
            have hyz : y ≠ z := fun e => hnot (by simp [patVars, e])
            simp [varCount, hyz]; exact ihr (fun hm => hnot (by simp [patVars, hm]))
  have hsing : isSingTok q (Sym.var z) = true := by
    simp only [isSingTok, decide_eq_true_eq]
    rw [hq_split, hvc_app, hvc_app, hvc_zero p₁ hz_not1, hvc_zero p₂ hz_not2]
    simp [varCount]
  have hfa_not_q : fa ∉ patVars q := fun hm => by
    have hlt := lt_freshBase_of_mem_patVars hm; dsimp [fa] at hlt; omega
  have hfb_not_q : fb ∉ patVars q := fun hm => by
    have hlt := lt_freshBase_of_mem_patVars hm; dsimp [fb] at hlt; omega
  have hfa_p1 : fa ∉ patVars p₁ := fun hm =>
    hfa_not_q (by rw [hq_split, patVars_append, patVars_append]; simp [hm])
  have hfb_p1 : fb ∉ patVars p₁ := fun hm =>
    hfb_not_q (by rw [hq_split, patVars_append, patVars_append]; simp [hm])
  have hfa_p2 : fa ∉ patVars p₂ := fun hm =>
    hfa_not_q (by rw [hq_split, patVars_append, patVars_append]; simp [hm])
  have hfb_p2 : fb ∉ patVars p₂ := fun hm =>
    hfb_not_q (by rw [hq_split, patVars_append, patVars_append]; simp [hm])
  have hfab : fa ≠ fb := by dsimp [fa, fb]; omega
  let h_exp : GroundSubst Bool :=
    { toFun := fun u => if u = fa then [c₁] else if u = fb then [c₂] else h.toFun u
      nonempty := fun u => by split_ifs <;> simp [h.nonempty u] }
  have hmem_exp : evalPat h q ∈ shortestWordsFinset (p₁ ++ [Sym.var fa, Sym.var fb] ++ p₂) := by
    rw [mem_shortestWordsFinset_iff]
    refine ⟨⟨h_exp, ?_⟩, ?_⟩
    · have hc1 : evalPat h_exp p₁ = evalPat h p₁ :=
        evalPat_congr_on_vars (fun u hu => by
          have u1 : u ≠ fa := fun e => hfa_p1 (e ▸ hu)
          have u2 : u ≠ fb := fun e => hfb_p1 (e ▸ hu)
          simp [h_exp, u1, u2])
      have hc2 : evalPat h_exp p₂ = evalPat h p₂ :=
        evalPat_congr_on_vars (fun u hu => by
          have u1 : u ≠ fa := fun e => hfa_p2 (e ▸ hu)
          have u2 : u ≠ fb := fun e => hfb_p2 (e ▸ hu)
          simp [h_exp, u1, u2])
      have hba : fb ≠ fa := Ne.symm hfab
      have hlhs : evalPat h_exp (p₁ ++ [Sym.var fa, Sym.var fb] ++ p₂) =
          evalPat h p₁ ++ [c₁, c₂] ++ evalPat h p₂ := by
        simp [evalPat_append, evalPat, evalSym, hc1, hc2, h_exp, hba, List.append_assoc]
      have hrhs : evalPat h q = evalPat h p₁ ++ [c₁, c₂] ++ evalPat h p₂ := by
        rw [hq_split]; simp [evalPat_append, evalPat, evalSym, hhz2, List.append_assoc]
      rw [hlhs, hrhs]
    · rw [hlen, hq_split]; simp <;> omega
  have hsub := subset_oneStepUnionAux q fa fb [] p₁ p₂ z hsing
  simp only [List.nil_append] at hsub
  have htarget := hsub hmem_exp
  rwa [← hq_split] at htarget

/-- **Theorem N7 (Unconditional All-Length Compressed Union-Measure Bound at `Δ = 1`)**:
    Over **every** alphabet `α` (`[DecidableEq α]`, `a0 ≠ a1`) and for **every** pair of patterns
    `p, q : List (Sym α)` of **arbitrary length** satisfying `p.length = q.length + 1`,
    if `shortestSlice α p ⊆ oneStepSlice α q` (in particular, if `patLang α p ⊆ patLang α q`), then
    `2 ^ (excess q - excess p) ≤ 2 * excess q + 1`! -/
theorem delta_one_exponential_excess_bound {α : Type} [DecidableEq α] {a0 a1 : α}
    (hne : a0 ≠ a1) {p q : List (Sym α)}
    (hlen : p.length = q.length + 1)
    (hsub : shortestSlice α p ⊆ oneStepSlice α q) :
    2 ^ (excess q - excess p) ≤ 2 * excess q + 1 := by
  by_cases hle : excess q ≤ excess p
  · have h0 : excess q - excess p = 0 := by omega
    rw [h0]; simp
  · rcases exists_compressed_delta_one_reduction hne hlen hsub with
      ⟨p₀, q₀, hp0_len, hcomp0, hex_q0, hex_p0, _, _, hsub0⟩
    have hex0_lt : excess p₀ ≤ excess q₀ := by omega
    let fa := freshBase q₀
    let fb := freshBase q₀ + 1
    have hfa_not : fa ∉ patVars q₀ := fun hm => by
      have hlt := lt_freshBase_of_mem_patVars hm; dsimp [fa] at hlt; omega
    have hfb_not : fb ∉ patVars q₀ := fun hm => by
      have hlt := lt_freshBase_of_mem_patVars hm; dsimp [fb] at hlt; omega
    have hfab : fa ≠ fb := by dsimp [fa, fb]; omega
    have hfin_sub : shortestWordsFinset p₀ ⊆ oneStepUnionAux q₀ fa fb [] q₀ := by
      intro w hw
      exact oneStepSlice_sub_oneStepUnionAux q₀
        (hsub0 ((mem_shortestWordsFinset_iff p₀ w).mp hw))
    have hcard_le1 : (shortestWordsFinset p₀).card ≤ (oneStepUnionAux q₀ fa fb [] q₀).card :=
      Finset.card_le_card hfin_sub
    have hcard_le2 : (oneStepUnionAux q₀ fa fb [] q₀).card ≤
        countTrue (isSingTok q₀) q₀ * 2 ^ ((patVars q₀).card + 1) :=
      oneStepUnionAux_card_le q₀ hfa_not hfb_not hfab [] q₀ rfl
    have hsing_ub : countTrue (isSingTok q₀) q₀ ≤ 2 * excess q₀ + 1 :=
      (compressed_length_le_four_excess_add_one hcomp0).1
    have hp0_card : (shortestWordsFinset p₀).card = 2 ^ (patVars p₀).card :=
      shortestWordsFinset_card p₀
    have hpv_rel : (patVars p₀).card = ((patVars q₀).card + 1) + (excess q₀ - excess p₀) := by
      have c1 := patVars_card_le_length p₀
      have c2 := patVars_card_le_length q₀
      unfold excess at hex0_lt ⊢
      omega
    have hpow_mul : 2 ^ (patVars p₀).card =
        2 ^ (excess q₀ - excess p₀) * 2 ^ ((patVars q₀).card + 1) := by
      rw [hpv_rel, Nat.pow_add, Nat.mul_comm]
    have hineq : 2 ^ (excess q₀ - excess p₀) * 2 ^ ((patVars q₀).card + 1) ≤
        (2 * excess q₀ + 1) * 2 ^ ((patVars q₀).card + 1) := by
      calc 2 ^ (excess q₀ - excess p₀) * 2 ^ ((patVars q₀).card + 1)
          = (shortestWordsFinset p₀).card := by rw [hp0_card, hpow_mul]
        _ ≤ countTrue (isSingTok q₀) q₀ * 2 ^ ((patVars q₀).card + 1) := by omega
        _ ≤ (2 * excess q₀ + 1) * 2 ^ ((patVars q₀).card + 1) :=
            Nat.mul_le_mul_right _ hsing_ub
    have hpos_pow : 0 < 2 ^ ((patVars q₀).card + 1) := pow2_pos _
    have hdiv : 2 ^ (excess q₀ - excess p₀) ≤ 2 * excess q₀ + 1 :=
      Nat.le_of_mul_le_mul_right hineq hpos_pow
    have hdiff_le : excess q - excess p ≤ excess q₀ - excess p₀ := by omega
    have hpow_mono : 2 ^ (excess q - excess p) ≤ 2 ^ (excess q₀ - excess p₀) :=
      pow2_mono hdiff_le
    rw [hex_q0] at hdiv hpow_mono
    exact Nat.le_trans hpow_mono hdiv

/-- Contrapositive All-Length `Δ = 1` Monotonicity Theorem in the Exponential-Dominance Regime. -/
theorem delta_one_monotonicity_of_exp_dominance {α : Type} [DecidableEq α] {a0 a1 : α}
    (hne : a0 ≠ a1) {p q : List (Sym α)}
    (hlen : p.length = q.length + 1)
    (hdom : excess q ≤ excess p ∨ 2 * excess q + 1 < 2 ^ (excess q - excess p))
    (hstrict : patLang α p ⊂ patLang α q) :
    luoMeasure q < luoMeasure p := by
  rcases hdom with hle | hgt
  · rw [luoMeasure_eq_length_add_excess q, luoMeasure_eq_length_add_excess p]
    omega
  · have hslice := shortestSlice_sub_oneStepSlice_of_patLang_sub hlen hstrict.1
    have hub := delta_one_exponential_excess_bound hne hlen hslice
    omega

end PatlangInclusionDepth
