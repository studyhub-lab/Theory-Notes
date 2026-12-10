import PatlangInclusionDepth.NonMorphicExcessOne

/-!
# Theorem N5: Constructive Factor-Avoiding Words and Unconditional All-Length,
# All-Excess Co-Finite Non-Morphic Monotonicity (`0 sorry`)

Upgrades Theorem N4 (`excess q ≤ 2`) to **arbitrary excess `excess q ≥ 0`** across **all**
pattern lengths `n ≥ 1` and **all** alphabets `α` possessing at least two distinct letters `a0 ≠ a1`:

1. **Endpoint Peeling Lemmas (`head_singleton_of_one_zero_word`, `last_singleton_of_end_zero_word`)**:
   If `{w : List α | w.length = n} ⊆ patLang α q` with `1 ≤ excess q`, then `q` is terminal-free
   (`IsTerminalFree q`), `4 ≤ q.length ≤ n`, and `q = (Sym.var yL :: P) ++ [Sym.var yR]` where
   `yL ∉ patVars P`, `yR ∉ patVars P`, `1 ≤ excess P`, `luoMeasure q = luoMeasure P + 2`,
   and **every** word `u : List α` of length `n - 2` contains an evaluation of `P` as a contiguous
   factor (`HasPatFactor α P u`).
2. **Constructive Exact-Length Factor-Avoiding Word Theorem (`exists_avoiding_word_of_excess_pos`)**:
   For **every** terminal-free pattern `P : List (Sym α)` with `1 ≤ excess P`, there exists an
   explicit binary word `w : List α` over `{a0, a1}` of length **exactly `luoMeasure P`** containing
   no evaluation of `P` as a contiguous factor (`¬ HasPatFactor α P w`).
3. **Main Theorem N5 (`cofinite_all_excess_strict_monotonicity`)**:
   For **every** alphabet `α` with `a0 ≠ a1`, **every** non-empty `p` with `excess p = 0`, and
   **every** pattern `q` of **arbitrary excess `excess q`**,
   `patLang α p ⊂ patLang α q → luoMeasure q < luoMeasure p`.
-/

namespace PatlangInclusionDepth

/-! ### 1. Contiguous Substring Factors and Self-Contained List Helpers -/

/-- `sub` occurs as a contiguous factor (substring) of `w`. -/
def IsSublistFactor {β : Type} (sub w : List β) : Prop :=
  ∃ pre suf : List β, w = pre ++ sub ++ suf

/-- `w` contains some non-erasing evaluation `evalPat h P` as a contiguous factor. -/
def HasPatFactor (α : Type) (P : List (Sym α)) (w : List α) : Prop :=
  ∃ h : GroundSubst α, IsSublistFactor (evalPat h P) w

theorem isSublistFactor_of_take {β : Type} {sub w : List β} {k : Nat}
    (hf : IsSublistFactor sub (w.take k)) : IsSublistFactor sub w := by
  rcases hf with ⟨pre, suf, heq⟩
  refine ⟨pre, suf ++ w.drop k, ?_⟩
  have htd : w.take k ++ w.drop k = w := List.take_append_drop k w
  calc
    w = w.take k ++ w.drop k := htd.symm
    _ = pre ++ sub ++ (suf ++ w.drop k) := by rw [heq]; simp [List.append_assoc]

theorem hasPatFactor_of_take {α : Type} {P : List (Sym α)} {w : List α} {k : Nat}
    (hf : HasPatFactor α P (w.take k)) : HasPatFactor α P w := by
  rcases hf with ⟨h, hfac⟩
  exact ⟨h, isSublistFactor_of_take hfac⟩

theorem length_le_of_isSublistFactor {β : Type} {sub w : List β}
    (hf : IsSublistFactor sub w) : sub.length ≤ w.length := by
  rcases hf with ⟨pre, suf, rfl⟩
  simp; omega

theorem eq_replicate_length {β : Type} {a : β} :
    ∀ (l : List β), (∀ x ∈ l, x = a) → l = List.replicate l.length a
  | [], _ => rfl
  | b :: rest, hall => by
      have hb : b = a := hall b (by simp)
      have hrest : rest = List.replicate rest.length a :=
        eq_replicate_length rest (fun x hx => hall x (by simp [hx]))
      simp [List.replicate, hb, ← hrest]

theorem mem_evalPat_of_var_mem {α : Type} {x : Nat} :
    ∀ {P : List (Sym α)}, x ∈ patVars P → ∀ (h : GroundSubst α) {b : α},
      b ∈ h.toFun x → b ∈ evalPat h P
  | [], hx, _, _, _ => by simp [patVars] at hx
  | Sym.const c :: rest, hx, h, b, hb => by
      simp only [patVars_const] at hx
      simp only [evalPat, evalSym]
      exact List.mem_append_right _ (mem_evalPat_of_var_mem hx h hb)
  | Sym.var y :: rest, hx, h, b, hb => by
      simp only [patVars_var, Finset.mem_insert] at hx
      simp only [evalPat, evalSym]
      rcases hx with rfl | htail
      · exact List.mem_append_left _ hb
      · exact List.mem_append_right _ (mem_evalPat_of_var_mem htail h hb)

theorem split_last {β : Type} : ∀ (l : List β), l ≠ [] → ∃ init : List β, ∃ b : β, l = init ++ [b]
  | [], h => absurd rfl h
  | [b], _ => ⟨[], b, rfl⟩
  | a :: b :: rest, _ => by
      rcases split_last (b :: rest) (List.cons_ne_nil b rest) with ⟨init, last, heq⟩
      exact ⟨a :: init, last, by simp [heq]⟩

theorem append_singleton_inj {β : Type} :
    ∀ {l₁ l₂ : List β} {b₁ b₂ : β}, l₁ ++ [b₁] = l₂ ++ [b₂] → l₁ = l₂ ∧ b₁ = b₂
  | [], [], b₁, b₂, h => by simp at h; exact ⟨rfl, h⟩
  | [], a :: rest, b₁, b₂, h => by
      have hl := congrArg List.length h; simp at hl <;> omega
  | a :: rest, [], b₁, b₂, h => by
      have hl := congrArg List.length h; simp at hl <;> omega
  | a₁ :: r₁, a₂ :: r₂, b₁, b₂, h => by
      simp only [List.cons_append, List.cons.injEq] at h
      rcases append_singleton_inj h.2 with ⟨hr, hb⟩
      rw [h.1, hr]
      exact ⟨rfl, hb⟩

theorem append_eq_append_cases {β : Type} :
    ∀ (w₁ w₂ u v : List β), w₁ ++ w₂ = u ++ v →
      (∃ r : List β, w₁ = u ++ r ∧ r ++ w₂ = v) ∨
      (∃ r : List β, r ≠ [] ∧ u = w₁ ++ r ∧ w₂ = r ++ v)
  | [], w₂, [], v, h => Or.inl ⟨[], rfl, h⟩
  | [], w₂, b :: u', v, h => Or.inr ⟨b :: u', List.cons_ne_nil _ _, rfl, h⟩
  | a :: w₁', w₂, [], v, h => Or.inl ⟨a :: w₁', rfl, h⟩
  | a :: w₁', w₂, b :: u', v, h => by
      simp only [List.cons_append, List.cons.injEq] at h
      rcases h with ⟨rfl, htail⟩
      rcases append_eq_append_cases w₁' w₂ u' v htail with ⟨r, hw1, hv⟩ | ⟨r, hrne, hu, hw2⟩
      · exact Or.inl ⟨r, by simp [hw1], hv⟩
      · exact Or.inr ⟨r, hrne, by simp [hu], hw2⟩

theorem factor_append_or {β : Type} {sub₁ sub₂ w₁ w₂ : List β}
    (hf : IsSublistFactor (sub₁ ++ sub₂) (w₁ ++ w₂)) :
    IsSublistFactor sub₁ w₁ ∨ IsSublistFactor sub₂ w₂ := by
  rcases hf with ⟨pre, suf, heq⟩
  have hassoc : w₁ ++ w₂ = (pre ++ sub₁) ++ (sub₂ ++ suf) := by
    rw [heq]; simp [List.append_assoc]
  rcases append_eq_append_cases w₁ w₂ (pre ++ sub₁) (sub₂ ++ suf) hassoc with
    ⟨r, hw1, _⟩ | ⟨r, _, _, hw2⟩
  · exact Or.inl ⟨pre, r, by simpa [List.append_assoc] using hw1⟩
  · exact Or.inr ⟨r, suf, by simpa [List.append_assoc] using hw2⟩

/-! ### 2. Variable-Set Helpers on `patVars`, `excess`, and `luoMeasure` -/

theorem patVars_append_eq {α : Type} (p₁ p₂ : List (Sym α)) :
    patVars (p₁ ++ p₂) = patVars p₁ ∪ patVars p₂ := by
  induction p₁ with
  | nil => simp [patVars]
  | cons s rest ih =>
      cases s with
      | const _ => simp [patVars, ih]
      | var _ => simp [patVars, ih, Finset.insert_union]

theorem luoMeasure_append_disjoint {α : Type} {p₁ p₂ : List (Sym α)}
    (hdisj : Disjoint (patVars p₁) (patVars p₂)) :
    luoMeasure (p₁ ++ p₂) = luoMeasure p₁ + luoMeasure p₂ := by
  unfold luoMeasure
  rw [List.length_append, patVars_append_eq, Finset.card_union_of_disjoint hdisj]
  have hc1 := patVars_card_le_length p₁
  have hc2 := patVars_card_le_length p₂
  omega

theorem excess_append_disjoint {α : Type} {p₁ p₂ : List (Sym α)}
    (hdisj : Disjoint (patVars p₁) (patVars p₂)) :
    excess (p₁ ++ p₂) = excess p₁ + excess p₂ := by
  unfold excess
  rw [List.length_append, patVars_append_eq, Finset.card_union_of_disjoint hdisj]
  have hc1 := patVars_card_le_length p₁
  have hc2 := patVars_card_le_length p₂
  omega

theorem excess_cons_singleton_var {α : Type} {y : Nat} {P' : List (Sym α)}
    (hy : y ∉ patVars P') :
    excess (Sym.var y :: P') = excess P' ∧ luoMeasure (Sym.var y :: P') = luoMeasure P' + 1 := by
  have hc := patVars_card_le_length P'
  constructor
  · unfold excess; simp [patVars_var, Finset.card_insert_of_notMem hy] <;> omega
  · unfold luoMeasure; simp [patVars_var, Finset.card_insert_of_notMem hy] <;> omega

theorem excess_snoc_singleton_var {α : Type} {y : Nat} {P' : List (Sym α)}
    (hy : y ∉ patVars P') :
    excess (P' ++ [Sym.var y]) = excess P' ∧ luoMeasure (P' ++ [Sym.var y]) = luoMeasure P' + 1 := by
  have hdisj : Disjoint (patVars P') (patVars ([Sym.var y] : List (Sym α))) := by
    simp [patVars, hy]
  rw [excess_append_disjoint hdisj, luoMeasure_append_disjoint hdisj]
  simp [excess, luoMeasure, patVars]

theorem length_ge_two_of_excess_pos_tf {α : Type} {P : List (Sym α)}
    (htf : IsTerminalFree P) (hex : 1 ≤ excess P) : 2 ≤ P.length := by
  cases P with
  | nil => simp [excess] at hex
  | cons s rest =>
      cases rest with
      | nil =>
          cases s with
          | const _ => simp [IsTerminalFree] at htf
          | var _ => simp [excess, patVars] at hex
      | cons _ _ => simp <;> omega

/-! ### 3. Base Case 4a: Single-Variable Power `x^m` Avoided by `a0^(m-1) ++ [a1] ++ a0^(m-1)` -/

theorem eq_replicate_of_tf_card_one {α : Type} :
    ∀ {P : List (Sym α)} {x : Nat}, IsTerminalFree P → patVars P ⊆ {x} →
      P = List.replicate P.length (Sym.var x)
  | [], _, _, _ => rfl
  | Sym.const _ :: _, _, htf, _ => by simp [IsTerminalFree] at htf
  | Sym.var y :: rest, x, htf, hsub => by
      simp only [IsTerminalFree] at htf
      have hy : y = x := Finset.mem_singleton.mp (hsub (by simp [patVars]))
      subst hy
      have hsub' : patVars rest ⊆ {y} := fun z hz => hsub (by simp [patVars, hz])
      simpa only [List.length_cons,List.replicate_succ] using
        congrArg (List.cons (Sym.var y)) (eq_replicate_of_tf_card_one htf hsub')

/-- Self-contained character counter independent of standard library lemma renamings. -/
def countEq {α : Type} [DecidableEq α] (a : α) : List α → Nat
  | [] => 0
  | x :: xs => (if x = a then 1 else 0) + countEq a xs

theorem countEq_append {α : Type} [DecidableEq α] (a : α) (l₁ l₂ : List α) :
    countEq a (l₁ ++ l₂) = countEq a l₁ + countEq a l₂ := by
  induction l₁ with
  | nil => simp [countEq]
  | cons x xs ih => simp [countEq, ih]; omega

theorem countEq_pos_of_mem {α : Type} [DecidableEq α] {a : α} :
    ∀ {l : List α}, a ∈ l → 1 ≤ countEq a l
  | [], h => by cases h
  | x :: xs, h => by
      simp only [List.mem_cons] at h
      simp only [countEq]
      rcases h with rfl | htail
      · simp <;> omega
      · have ih := countEq_pos_of_mem htail; omega

theorem countEq_replicate_ne {α : Type} [DecidableEq α] {a0 a1 : α} (hne : a0 ≠ a1) :
    ∀ k : Nat, countEq a1 (List.replicate k a0) = 0
  | 0 => rfl
  | k + 1 => by simp [List.replicate, countEq, hne, countEq_replicate_ne hne k]

theorem countEq_eval_replicate_ge {α : Type} [DecidableEq α] (a1 : α) (h : GroundSubst α)
    (x : Nat) (ha1 : a1 ∈ h.toFun x) :
    ∀ m : Nat, m ≤ countEq a1 (evalPat h (List.replicate m (Sym.var x)))
  | 0 => by simp [countEq, evalPat]
  | m + 1 => by
      simp only [List.replicate, evalPat, evalSym, countEq_append]
      have h1 : 1 ≤ countEq a1 (h.toFun x) := countEq_pos_of_mem ha1
      have hm := countEq_eval_replicate_ge a1 h x ha1 m
      omega

theorem countEq_le_of_isSublistFactor {α : Type} [DecidableEq α] (a : α) {sub w : List α}
    (hf : IsSublistFactor sub w) : countEq a sub ≤ countEq a w := by
  rcases hf with ⟨pre, suf, rfl⟩
  simp only [countEq_append]; omega

private theorem prefix_before_marker {α : Type} {a : α} (sub left right suf : List α)
    (hn : a ∉ sub) (eq : sub ++ suf = left ++ (a :: right)) :
    ∃ tail, left = sub ++ tail := by
  induction sub generalizing left with
  | nil => exact ⟨left,rfl⟩
  | cons b bs ih =>
      cases left with
      | nil =>
          have hba : b = a := (List.cons.inj eq).1
          exact False.elim (hn (hba ▸ List.mem_cons_self))
      | cons c cs =>
          obtain ⟨rfl,ht⟩ := List.cons.inj eq
          obtain ⟨r,hr⟩ := ih cs (fun hm => hn (List.mem_cons_of_mem _ hm)) ht
          exact ⟨r,congrArg (List.cons b) hr⟩

theorem factor_of_not_mem_mid {α : Type} {a1 : α} {sub left right : List α}
    (hnot : a1 ∉ sub) (hf : IsSublistFactor sub (left ++ [a1] ++ right)) :
    IsSublistFactor sub left ∨ IsSublistFactor sub right := by
  rcases hf with ⟨pre,suf,heq⟩
  have h : left ++ (a1 :: right) = pre ++ (sub ++ suf) := by
    simpa [List.append_assoc] using heq
  rcases append_eq_append_cases left (a1 :: right) pre (sub ++ suf) h with
    ⟨r,hl,hr⟩ | ⟨r,hn,_,hr⟩
  · obtain ⟨t,ht⟩ := prefix_before_marker sub r right suf hnot hr.symm
    exact Or.inl ⟨pre,t,by simpa [ht,List.append_assoc] using hl⟩
  · cases r with
    | nil => exact False.elim (hn rfl)
    | cons b bs =>
       exact Or.inr ⟨bs,suf,by simpa [List.append_assoc] using (List.cons.inj hr).2⟩

/-- For `m ≥ 2` and `a0 ≠ a1`, `a0^(m-1) ++ [a1] ++ a0^(m-1)` (length `2m - 1`) avoids `x^m`. -/
theorem avoid_single_var_power {α : Type} [DecidableEq α] {a0 a1 : α} (hne : a0 ≠ a1)
    (x m : Nat) (hm : 2 ≤ m) :
    let w := List.replicate (m - 1) a0 ++ [a1] ++ List.replicate (m - 1) a0
    w.length = 2 * m - 1 ∧ ¬ HasPatFactor α (List.replicate m (Sym.var x)) w := by
  dsimp only
  refine ⟨by simp; omega, ?_⟩
  rintro ⟨h, hfac⟩
  let w := List.replicate (m - 1) a0 ++ [a1] ++ List.replicate (m - 1) a0
  by_cases ha1 : a1 ∈ h.toFun x
  · have hc_sub : m ≤ countEq a1 (evalPat h (List.replicate m (Sym.var x))) :=
      countEq_eval_replicate_ge a1 h x ha1 m
    have hc_le : countEq a1 (evalPat h (List.replicate m (Sym.var x))) ≤ countEq a1 w :=
      countEq_le_of_isSublistFactor a1 hfac
    have hc_zero : countEq a1 (List.replicate (m - 1) a0) = 0 :=
      countEq_replicate_ne hne (m - 1)
    have hc_w : countEq a1 w = 1 := by
      dsimp [w]; simp [countEq_append, countEq, hc_zero]
    omega
  · have hnot_eval : a1 ∉ evalPat h (List.replicate m (Sym.var x)) := by
      intro hmem
      have hex : ∀ k, a1 ∈ evalPat h (List.replicate k (Sym.var x)) → a1 ∈ h.toFun x := by
        intro k
        induction k with
        | zero => intro hm0; simp [evalPat] at hm0
        | succ k' ih =>
            intro hmk
            simp only [List.replicate, evalPat, evalSym, List.mem_append] at hmk
            exact hmk.elim id ih
      exact ha1 (hex m hmem)
    have hlen_ge : m ≤ (evalPat h (List.replicate m (Sym.var x))).length := by
      simpa using evalPat_length_ge h (List.replicate m (Sym.var x))
    rcases factor_of_not_mem_mid hnot_eval hfac with hleft | hright
    · have hle := length_le_of_isSublistFactor hleft
      simp at hle; omega
    · have hle := length_le_of_isSublistFactor hright
      simp at hle; omega




theorem factor_of_stepWord_eq {α : Type} {a0 a1 : α} :
    ∀ (k l : Nat) {sub : List α}, IsSublistFactor sub (List.replicate k a0 ++ List.replicate l a1) →
      ∃ c d : Nat, c ≤ k ∧ d ≤ l ∧ sub = List.replicate c a0 ++ List.replicate d a1 := by
  intro k l sub hfac
  rcases hfac with ⟨pre, suf, heq⟩
  rcases append_eq_append_cases (List.replicate k a0) (List.replicate l a1) (pre ++ sub) suf
      (by simpa [List.append_assoc] using heq) with ⟨r, hk, _⟩ | ⟨r, _, hu, hl⟩
  · have hall0 : ∀ x ∈ sub, x = a0 := fun x hx =>
      mem_replicate_eq (by rw [hk]; simp [hx])
    have hsub_eq : sub = List.replicate sub.length a0 := eq_replicate_length sub hall0
    have hlen_le : sub.length ≤ k := by
      have hl' := congrArg List.length hk; simp at hl'; omega
    exact ⟨sub.length, 0, hlen_le, Nat.zero_le _, by simp [← hsub_eq]⟩
  · have hall1_r : ∀ x ∈ r, x = a1 := fun x hx =>
      mem_replicate_eq (by rw [hl]; simp [hx])
    have hr_eq : r = List.replicate r.length a1 := eq_replicate_length r hall1_r
    have hr_le : r.length ≤ l := by
      have hl' := congrArg List.length hl; simp at hl'; omega
    rcases append_eq_append_cases pre sub (List.replicate k a0) r hu with
      ⟨_, _, hsub⟩ | ⟨r', _, hk_eq, hsub⟩
    · have hall1_sub : ∀ x ∈ sub, x = a1 := fun x hx =>
        hall1_r x (by rw [← hsub]; simp [hx])
      have hsub_eq : sub = List.replicate sub.length a1 := eq_replicate_length sub hall1_sub
      have hsub_le : sub.length ≤ l := by
        have hl' := congrArg List.length hsub; simp at hl'; omega
      exact ⟨0, sub.length, Nat.zero_le _, hsub_le, by simp [← hsub_eq]⟩
    · have hall0_r' : ∀ x ∈ r', x = a0 := fun x hx =>
        mem_replicate_eq (by rw [hk_eq]; simp [hx])
      have hr'_eq : r' = List.replicate r'.length a0 := eq_replicate_length r' hall0_r'
      have hr'_le : r'.length ≤ k := by
        have hl' := congrArg List.length hk_eq; simp at hl'; omega
      refine ⟨r'.length, r.length, hr'_le, hr_le, ?_⟩
      rw [hsub, ← hr'_eq, ← hr_eq]

theorem split_tokens_at_step_transition {α : Type} {a0 a1 : α} (h : GroundSubst α) :
    ∀ (P : List (Sym α)) (c d : Nat), IsTerminalFree P → 1 ≤ c → 1 ≤ d →
      evalPat h P = List.replicate c a0 ++ List.replicate d a1 →
      (∃ P₁ P₂ : List (Sym α), P₁ ≠ [] ∧ P₂ ≠ [] ∧ P = P₁ ++ P₂ ∧
        (∀ x ∈ patVars P₁, ∀ b ∈ h.toFun x, b = a0) ∧
        (∀ x ∈ patVars P₂, ∀ b ∈ h.toFun x, b = a1)) ∨
      (∃ P₁ P₂ : List (Sym α), ∃ z : Nat, P = P₁ ++ [Sym.var z] ++ P₂ ∧
        a0 ∈ h.toFun z ∧ a1 ∈ h.toFun z ∧
        (∀ x ∈ patVars P₁, ∀ b ∈ h.toFun x, b = a0) ∧
        (∀ x ∈ patVars P₂, ∀ b ∈ h.toFun x, b = a1)) := by
  intro P
  induction P with
  | nil =>
      intro c d _ hc _ heq
      have hl := congrArg List.length heq; simp [evalPat] at hl; omega
  | cons s rest ih =>
      intro c d htf hc hd heq
      cases s with
      | const _ => simp [IsTerminalFree] at htf
      | var y =>
          simp only [IsTerminalFree] at htf
          simp only [evalPat, evalSym] at heq
          rcases append_eq_append_cases (List.replicate c a0) (List.replicate d a1)
              (h.toFun y) (evalPat h rest) heq.symm with
            ⟨r, hy_all0_split, hrest_eq⟩ | ⟨r, hr_ne, hy_split, hrest_all1⟩
          · have hy_all0 : ∀ b ∈ h.toFun y, b = a0 := fun b hb =>
              mem_replicate_eq (n := c) (by rw [hy_all0_split]; simp [hb])
            cases hr : r with
            | nil =>
                rw [hr, List.nil_append] at hrest_eq
                have hrest_ne : rest ≠ [] := by
                  intro hnil; rw [hnil] at hrest_eq; simp [evalPat] at hrest_eq; omega
                refine Or.inl ⟨[Sym.var y], rest, List.cons_ne_nil _ _, hrest_ne, rfl, ?_, ?_⟩
                · intro x hx b hb
                  have hxy : x = y := Finset.mem_singleton.mp (by simpa [patVars] using hx)
                  subst hxy; exact hy_all0 b hb
                · intro x hx b hb
                  have hm : b ∈ evalPat h rest := mem_evalPat_of_var_mem hx h hb
                  rw [← hrest_eq] at hm
                  exact mem_replicate_eq hm
            | cons rc rtail =>
                have hr_all0 : ∀ b ∈ (rc :: rtail), b = a0 := fun b hb =>
                  mem_replicate_eq (n := c) (by rw [hy_all0_split, hr]; simp [hb])
                have hr_rep : rc :: rtail = List.replicate (rc :: rtail).length a0 :=
                  eq_replicate_length (rc :: rtail) hr_all0
                rw [hr] at hrest_eq
                have hrest_eq' : evalPat h rest =
                    List.replicate (rc :: rtail).length a0 ++ List.replicate d a1 := by
                  rw [← hr_rep]; exact hrest_eq.symm
                rcases ih (rc :: rtail).length d htf (by simp) hd hrest_eq' with
                  ⟨P₁, P₂, h1ne, h2ne, hPeq, hall0, hall1⟩ |
                  ⟨P₁, P₂, z, hPeq, hz0, hz1, hall0, hall1⟩
                · refine Or.inl ⟨Sym.var y :: P₁, P₂, List.cons_ne_nil _ _, h2ne,
                    by simp [hPeq], ?_, hall1⟩
                  intro x hx b hb
                  simp only [patVars_var, Finset.mem_insert] at hx
                  rcases hx with rfl | hx'
                  · exact hy_all0 b hb
                  · exact hall0 x hx' b hb
                · refine Or.inr ⟨Sym.var y :: P₁, P₂, z, by simp [hPeq], hz0, hz1, ?_, hall1⟩
                  intro x hx b hb
                  simp only [patVars_var, Finset.mem_insert] at hx
                  rcases hx with rfl | hx'
                  · exact hy_all0 b hb
                  · exact hall0 x hx' b hb
          · have ha0_y : a0 ∈ h.toFun y := by
              rw [hy_split]
              exact List.mem_append_left _ (List.mem_replicate.mpr ⟨by omega, rfl⟩)
            have hr_all1 : ∀ b ∈ r, b = a1 := fun b hb =>
              mem_replicate_eq (n := d) (by rw [hrest_all1]; simp [hb])
            cases hr_case : r with
            | nil => exact absurd hr_case hr_ne
            | cons rb rrest =>
                have hrb1 : rb = a1 := hr_all1 rb (by rw [hr_case]; simp)
                have ha1_y : a1 ∈ h.toFun y := by
                  rw [hy_split, hr_case, hrb1]; simp
                have hall1_rest : ∀ x ∈ patVars rest, ∀ b ∈ h.toFun x, b = a1 := by
                  intro x hx b hb
                  have hm : b ∈ evalPat h rest := mem_evalPat_of_var_mem hx h hb
                  have hm2 : b ∈ List.replicate d a1 := by rw [hrest_all1]; simp [hm]
                  exact mem_replicate_eq hm2
                exact Or.inr ⟨[], rest, y, by simp, ha0_y, ha1_y,
                  by intro x hx; simp [patVars] at hx, hall1_rest⟩

theorem avoid_stepWord_of_indecomposable {α : Type} [DecidableEq α] {a0 a1 : α} (hne : a0 ≠ a1)
    {P : List (Sym α)} (htf : IsTerminalFree P) (hm : 2 ≤ P.length)
    (hno_head : ∀ y P', P = Sym.var y :: P' → y ∈ patVars P')
    (hno_tail : ∀ y P', P = P' ++ [Sym.var y] → y ∈ patVars P')
    (hno_split : ∀ P₁ P₂, P₁ ≠ [] → P₂ ≠ [] → P = P₁ ++ P₂ → ¬ Disjoint (patVars P₁) (patVars P₂)) :
    ¬ HasPatFactor α P (List.replicate (P.length - 1) a0 ++ List.replicate (P.length - 1) a1) := by
  rintro ⟨h, hfac⟩
  rcases factor_of_stepWord_eq (P.length - 1) (P.length - 1) hfac with ⟨c, d, hc_le, hd_le, heval⟩
  have hlen_ge : P.length ≤ (evalPat h P).length := evalPat_length_ge h P
  have hcd_sum : c + d = (evalPat h P).length := by
    have hl := congrArg List.length heval; simp at hl; omega
  have hc_pos : 1 ≤ c := by omega
  have hd_pos : 1 ≤ d := by omega
  rcases split_tokens_at_step_transition h P c d htf hc_pos hd_pos heval with
    ⟨P₁, P₂, h1ne, h2ne, hPeq, hall0, hall1⟩ |
    ⟨P₁, P₂, z, hPeq, hz0, hz1, hall0, hall1⟩
  · refine hno_split P₁ P₂ h1ne h2ne hPeq (Finset.disjoint_left.mpr ?_)
    intro x hx1 hx2
    cases hvx : h.toFun x with
    | nil => exact h.nonempty x hvx
    | cons b _ =>
        have hb0 : b = a0 := hall0 x hx1 b (by rw [hvx]; simp)
        have hb1 : b = a1 := hall1 x hx2 b (by rw [hvx]; simp)
        exact hne (hb0.symm.trans hb1)
  · have hz_not1 : z ∉ patVars P₁ := fun hz_in =>
      hne (hall0 z hz_in a1 hz1).symm
    have hz_not2 : z ∉ patVars P₂ := fun hz_in =>
      hne (hall1 z hz_in a0 hz0)
    have hP2_ne : P₂ ≠ [] := by
      intro hnil; subst hnil
      simp only [List.append_nil] at hPeq
      exact hz_not1 (hno_tail z P₁ hPeq)
    refine hno_split (P₁ ++ [Sym.var z]) P₂ (by simp) hP2_ne hPeq (Finset.disjoint_left.mpr ?_)
    intro x hx1 hx2
    rw [patVars_append_eq] at hx1
    simp only [Finset.mem_union, patVars, Finset.mem_insert, Finset.notMem_empty, or_false] at hx1
    rcases hx1 with hxP1 | rfl
    · cases hvx : h.toFun x with
      | nil => exact h.nonempty x hvx
      | cons b _ =>
          have hb0 : b = a0 := hall0 x hxP1 b (by rw [hvx]; simp)
          have hb1 : b = a1 := hall1 x hx2 b (by rw [hvx]; simp)
          exact hne (hb0.symm.trans hb1)
    · exact hz_not2 hx2



/-! ### 5. Constructive Exact-Length Factor-Avoiding Word Theorem (All Excesses `1 ≤ excess P`) -/

/-- **Constructive Factor-Avoiding Word Theorem**:
    For **every** terminal-free pattern `P : List (Sym α)` with `1 ≤ excess P` and any `a0 ≠ a1`,
    there exists a word `w : List α` of length **exactly `luoMeasure P`** such that
    `¬ HasPatFactor α P w`. -/
theorem exists_avoiding_word_of_excess_pos {α : Type} [DecidableEq α] {a0 a1 : α} (hne : a0 ≠ a1) :
    ∀ (m : Nat) (P : List (Sym α)), P.length ≤ m → IsTerminalFree P → 1 ≤ excess P →
      ∃ w : List α, w.length = luoMeasure P ∧ ¬ HasPatFactor α P w := by
  intro m
  induction m with
  | zero =>
      intro P hle htf hex
      have hm2 := length_ge_two_of_excess_pos_tf htf hex
      omega
  | succ m' ih =>
      intro P hle htf hex
      have hm2 : 2 ≤ P.length := length_ge_two_of_excess_pos_tf htf hex
      cases hP_head : P with
      | nil => rw [hP_head] at hm2; simp at hm2
      | cons s0 P_tail =>
          cases s0 with
          | const _ => rw [hP_head] at htf; simp [IsTerminalFree] at htf
          | var y0 =>
              rw [← hP_head]
              have htf_tail : IsTerminalFree P_tail := by
                rw [hP_head] at htf; simpa [IsTerminalFree] using htf
              by_cases hy0_in : y0 ∈ patVars P_tail
              · rcases split_last (Sym.var y0 :: P_tail) (List.cons_ne_nil _ _) with ⟨P_init, sL, hP_last⟩
                have hP_last_full : P = P_init ++ [sL] := hP_head.trans hP_last
                have htf_last : IsTerminalFree [sL] := by
                  have hall := (isTerminalFree_iff_no_const P).mp htf
                  rw [isTerminalFree_iff_no_const]
                  intro c hc
                  exact hall c (by rw [hP_last_full]; exact List.mem_append_right _ hc)
                cases sL with
                | const _ => simp [IsTerminalFree] at htf_last
                | var yL =>
                    have htf_init : IsTerminalFree P_init := by
                      have hall := (isTerminalFree_iff_no_const P).mp htf
                      rw [isTerminalFree_iff_no_const]
                      intro c hc
                      exact hall c (by rw [hP_last_full]; exact List.mem_append_left _ hc)
                    by_cases hyL_in : yL ∈ patVars P_init
                    · by_cases hsplit : ∃ P₁ P₂ : List (Sym α), P₁ ≠ [] ∧ P₂ ≠ [] ∧ P = P₁ ++ P₂ ∧
                          Disjoint (patVars P₁) (patVars P₂)
                      · rcases hsplit with ⟨P₁, P₂, h1ne, h2ne, hPsplit, hdisj⟩
                        have htf1 : IsTerminalFree P₁ := by
                          have hall := (isTerminalFree_iff_no_const P).mp htf
                          rw [isTerminalFree_iff_no_const]
                          intro c hc; exact hall c (by rw [hPsplit]; simp [hc])
                        have htf2 : IsTerminalFree P₂ := by
                          have hall := (isTerminalFree_iff_no_const P).mp htf
                          rw [isTerminalFree_iff_no_const]
                          intro c hc; exact hall c (by rw [hPsplit]; simp [hc])
                        have hex1 : 1 ≤ excess P₁ := by
                          cases hP1 : P₁ with
                          | nil => exact absurd hP1 h1ne
                          | cons s1 r1 =>
                              have hs1 : s1 = Sym.var y0 ∧ P_tail = r1 ++ P₂ := by
                                have heq : Sym.var y0 :: P_tail = (s1 :: r1) ++ P₂ :=
                                  hP_head.symm.trans (hPsplit.trans (by rw [hP1]))
                                simp only [List.cons_append, List.cons.injEq] at heq
                                exact ⟨heq.1.symm, heq.2⟩
                              rcases hs1 with ⟨rfl, htail_eq⟩
                              have hy0_P1 : y0 ∈ patVars (Sym.var y0 :: r1) := by simp [patVars]
                              have hy0_not_P2 : y0 ∉ patVars P₂ :=
                                Finset.disjoint_left.mp hdisj (by rw [hP1]; exact hy0_P1)
                              have hy0_r1 : y0 ∈ patVars r1 := by
                                rw [htail_eq, patVars_append_eq] at hy0_in
                                exact (Finset.mem_union.mp hy0_in).resolve_right hy0_not_P2
                              unfold excess
                              simp only [List.length_cons, patVars_var, Finset.insert_eq_of_mem hy0_r1]
                              have hc := patVars_card_le_length r1
                              omega
                        have hex2 : 1 ≤ excess P₂ := by
                          rcases split_last P₂ h2ne with ⟨r2, s2, hP2⟩
                          have hs2 : P_init = P₁ ++ r2 ∧ s2 = Sym.var yL := by
                            have heq : P_init ++ [Sym.var yL] = (P₁ ++ r2) ++ [s2] := by
                              rw [← hP_last_full, hPsplit, hP2]; simp [List.append_assoc]
                            obtain ⟨h₁,h₂⟩ := append_singleton_inj heq
                            exact ⟨h₁,h₂.symm⟩
                          rcases hs2 with ⟨hinit_eq, rfl⟩
                          have hyL_P2 : yL ∈ patVars P₂ := by
                            rw [hP2, patVars_append_eq]; simp [patVars]
                          have hyL_not_P1 : yL ∉ patVars P₁ :=
                            Finset.disjoint_right.mp hdisj hyL_P2
                          have hyL_r2 : yL ∈ patVars r2 := by
                            rw [hinit_eq, patVars_append_eq] at hyL_in
                            exact (Finset.mem_union.mp hyL_in).resolve_left hyL_not_P1
                          rw [hP2]
                          unfold excess
                          rw [List.length_append, patVars_append_eq]
                          have hsub : patVars r2 ∪ patVars ([Sym.var yL] : List (Sym α)) = patVars r2 := by
                            ext z; simp [patVars]; intro hzy; subst hzy; exact hyL_r2
                          rw [hsub]
                          have hc := patVars_card_le_length r2
                          simp; omega
                        have hlen1 : P₁.length ≤ m' := by
                          have h2pos := List.length_pos_iff.mpr h2ne
                          have hsum : P.length = P₁.length + P₂.length := by rw [hPsplit]; simp
                          omega
                        have hlen2 : P₂.length ≤ m' := by
                          have h1pos := List.length_pos_iff.mpr h1ne
                          have hsum : P.length = P₁.length + P₂.length := by rw [hPsplit]; simp
                          omega
                        rcases ih P₁ hlen1 htf1 hex1 with ⟨w₁, hw1_len, hw1_av⟩
                        rcases ih P₂ hlen2 htf2 hex2 with ⟨w₂, hw2_len, hw2_av⟩
                        refine ⟨w₁ ++ w₂, ?_, ?_⟩
                        · rw [List.length_append, hw1_len, hw2_len,
                              hPsplit, luoMeasure_append_disjoint hdisj]
                        · rintro ⟨h, hfac⟩
                          rw [hPsplit, evalPat_append] at hfac
                          rcases factor_append_or hfac with hf1 | hf2
                          · exact hw1_av ⟨h, hf1⟩
                          · exact hw2_av ⟨h, hf2⟩
                      · have hno_split : ∀ P₁ P₂, P₁ ≠ [] → P₂ ≠ [] → P = P₁ ++ P₂ →
                            ¬ Disjoint (patVars P₁) (patVars P₂) :=
                          fun P₁ P₂ h1 h2 heq hdisj => hsplit ⟨P₁, P₂, h1, h2, heq, hdisj⟩
                        by_cases hcard1 : (patVars P).card ≤ 1
                        · have hy0_P : y0 ∈ patVars P := by rw [hP_head]; simp [patVars]
                          have hcard_eq1 : (patVars P).card = 1 := by
                            have hpos : 0 < (patVars P).card := Finset.card_pos.mpr ⟨y0, hy0_P⟩
                            omega
                          have hsub_y0 : patVars P ⊆ {y0} := by
                            have heq_s : ({y0} : Finset Nat) = patVars P :=
                              Finset.eq_of_subset_of_card_le
                                (Finset.singleton_subset_iff.mpr hy0_P) (by simp [hcard_eq1])
                            rw [heq_s]
                          have hP_rep : P = List.replicate P.length (Sym.var y0) :=
                            eq_replicate_of_tf_card_one htf hsub_y0
                          have hmu_eq : luoMeasure P = 2 * P.length - 1 := by
                            unfold luoMeasure; rw [hcard_eq1]
                          rcases avoid_single_var_power (α := α) hne y0 P.length hm2 with ⟨hlen_w, hav_w⟩
                          exact ⟨_, by rw [hlen_w, hmu_eq], fun hf => hav_w (by simpa only [← hP_rep] using hf)⟩
                        · have hcard_ge2 : 2 ≤ (patVars P).card := by omega
                          have hmu_le : luoMeasure P ≤ 2 * P.length - 2 := by
                            unfold luoMeasure; omega
                          let w_step := List.replicate (P.length - 1) a0 ++ List.replicate (P.length - 1) a1
                          have hw_step_len : w_step.length = 2 * P.length - 2 := by
                            dsimp [w_step]; simp; omega
                          have hav_step : ¬ HasPatFactor α P w_step := by
                            refine avoid_stepWord_of_indecomposable hne htf hm2 ?_ ?_ hno_split
                            · intro y P' heq
                              have hcons := hP_head.symm.trans heq
                              simp only [List.cons.injEq] at hcons
                              rcases hcons with ⟨hvy, rfl⟩
                              cases hvy; exact hy0_in
                            · intro y P' heq
                              have hsnoc := hP_last_full.symm.trans heq
                              rcases append_singleton_inj hsnoc with ⟨rfl, hvy⟩
                              cases hvy; exact hyL_in
                          refine ⟨w_step.take (luoMeasure P), ?_, ?_⟩
                          · rw [List.length_take, hw_step_len]; omega
                          · exact fun hf => hav_step (hasPatFactor_of_take hf)
                    · rcases excess_snoc_singleton_var (α := α) (y := yL) (P' := P_init) hyL_in with
                        ⟨hex_eq, hmu_eq⟩
                      have hex_init : 1 ≤ excess P_init := by rw [← hex_eq, ← hP_last_full]; exact hex
                      have hlen_init : P_init.length ≤ m' := by
                        have hl : P.length = P_init.length + 1 := by rw [hP_last_full]; simp
                        omega
                      rcases ih P_init hlen_init htf_init hex_init with ⟨w', hw'_len, hw'_av⟩
                      refine ⟨w' ++ [a0], ?_, ?_⟩
                      · rw [List.length_append, hw'_len, hP_last_full, hmu_eq]; simp
                      · rintro ⟨h, pre, suf, heq⟩
                        rw [hP_last_full, evalPat_append] at heq
                        simp only [evalPat, evalSym, List.append_nil] at heq
                        have hy_ne : h.toFun yL ++ suf ≠ [] := by
                          intro hnil
                          exact h.nonempty yL (List.append_eq_nil_iff.mp hnil).1
                        rcases split_last (h.toFun yL ++ suf) hy_ne with ⟨ys_init, ys_last, hys⟩
                        have hlast_eq : w' ++ [a0] = (pre ++ evalPat h P_init ++ ys_init) ++ [ys_last] := by
                          rw [heq]; simp [List.append_assoc, hys]
                        rcases append_singleton_inj hlast_eq with ⟨hw'_eq, _⟩
                        exact hw'_av ⟨h, pre, ys_init, hw'_eq⟩
              · rcases excess_cons_singleton_var (α := α) (y := y0) (P' := P_tail) hy0_in with
                  ⟨hex_eq, hmu_eq⟩
                have hex_tail : 1 ≤ excess P_tail := by rw [← hex_eq, ← hP_head]; exact hex
                have hlen_tail : P_tail.length ≤ m' := by
                  have hl : P.length = P_tail.length + 1 := by rw [hP_head]; simp
                  omega
                rcases ih P_tail hlen_tail htf_tail hex_tail with ⟨w', hw'_len, hw'_av⟩
                refine ⟨a0 :: w', ?_, ?_⟩
                · rw [List.length_cons, hw'_len, hP_head, hmu_eq]
                · rintro ⟨h, pre, suf, heq⟩
                  rw [hP_head] at heq
                  simp only [evalPat, evalSym] at heq
                  have hpre_ne : pre ++ h.toFun y0 ≠ [] := by
                    intro hnil
                    exact h.nonempty y0 (List.append_eq_nil_iff.mp hnil).2
                  cases hpy : pre ++ h.toFun y0 with
                  | nil => exact absurd hpy hpre_ne
                  | cons c rest_pre =>
                      have hcons_eq : a0 :: w' = c :: (rest_pre ++ evalPat h P_tail ++ suf) := by
                        have hassoc : pre ++ (h.toFun y0 ++ evalPat h P_tail) ++ suf =
                            (pre ++ h.toFun y0) ++ evalPat h P_tail ++ suf := by
                          simp [List.append_assoc]
                        rw [heq, hassoc, hpy]; simp [List.append_assoc]
                      simp only [List.cons.injEq] at hcons_eq
                      exact hw'_av ⟨h, rest_pre, suf, hcons_eq.2⟩

/-! ### 6. Endpoint Peeling Lemmas & Main Theorem N5 (`cofinite_all_excess_strict_monotonicity`) -/

theorem head_singleton_of_one_zero_word {α : Type} {a0 a1 : α} (hne : a0 ≠ a1)
    {n : Nat} {yL : Nat} {q_tail : List (Sym α)}
    (hmem : a0 :: List.replicate (n - 1) a1 ∈ patLang α (Sym.var yL :: q_tail)) :
    yL ∉ patVars q_tail := by
  intro hy_in
  rcases hmem with ⟨h, hh⟩
  simp only [evalPat, evalSym] at hh
  cases hvy : h.toFun yL with
  | nil => exact h.nonempty yL hvy
  | cons c y_rest =>
      rw [hvy] at hh
      simp only [List.cons_append, List.cons.injEq] at hh
      rcases hh with ⟨rfl, htail_eq⟩
      have ha0_in_y : c ∈ h.toFun yL := by rw [hvy]; simp
      have ha0_in_tail : c ∈ evalPat h q_tail :=
        mem_evalPat_of_var_mem hy_in h ha0_in_y
      have ha0_in_rep : c ∈ List.replicate (n - 1) a1 := by
        rw [← htail_eq]; exact List.mem_append_right _ ha0_in_tail
      exact hne (mem_replicate_eq ha0_in_rep)

theorem last_singleton_of_end_zero_word {α : Type} {a0 a1 : α} (hne : a0 ≠ a1)
    {n : Nat} {yR : Nat} {q_init : List (Sym α)}
    (hmem : List.replicate (n - 1) a1 ++ [a0] ∈ patLang α (q_init ++ [Sym.var yR])) :
    yR ∉ patVars q_init := by
  intro hy_in
  rcases hmem with ⟨h, hh⟩
  rw [evalPat_append] at hh
  simp only [evalPat, evalSym, List.append_nil] at hh
  rcases split_last (h.toFun yR) (h.nonempty yR) with ⟨y_init, c, hvy⟩
  have hlast_eq : (evalPat h q_init ++ y_init) ++ [c] = List.replicate (n - 1) a1 ++ [a0] := by
    rw [← hh, hvy]; simp [List.append_assoc]
  rcases append_singleton_inj hlast_eq with ⟨hinit_eq, heqc⟩
  subst c
  have ha0_in_y : a0 ∈ h.toFun yR := by rw [hvy]; simp
  have ha0_in_init : a0 ∈ evalPat h q_init :=
    mem_evalPat_of_var_mem hy_in h ha0_in_y
  have ha0_in_rep : a0 ∈ List.replicate (n - 1) a1 := by
    rw [← hinit_eq]; exact List.mem_append_left _ ha0_in_init
  exact hne (mem_replicate_eq ha0_in_rep)

/-- **Theorem N5 (Unconditional All-Length, All-Excess Co-Finite Non-Morphic Monotonicity)**:
    For **every** alphabet `α` possessing two distinct letters `a0 ≠ a1` (including `Bool`,
    i.e., `|Σ| = 2`), **every** non-empty excess-zero target pattern `p` (`excess p = 0`, arbitrary
    length `|p| ≥ 1`, such as `regPat α n = x₀ x₁ ⋯ x_{n-1}`), and **every** superset pattern `q`
    of **arbitrary excess `excess q ≥ 0`**,
    `patLang α p ⊂ patLang α q` unconditionally implies `luoMeasure q < luoMeasure p`. -/
theorem cofinite_all_excess_strict_monotonicity {α : Type} [DecidableEq α] {a0 a1 : α}
    (hne : a0 ≠ a1) {p q : List (Sym α)}
    (hp : p ≠ []) (hex_p : excess p = 0)
    (hstrict : patLang α p ⊂ patLang α q) :
    luoMeasure q < luoMeasure p := by
  let n := p.length
  have hn_pos : 1 ≤ n := List.length_pos_iff.mpr hp
  have hmu_p : luoMeasure p = n := by
    rw [luoMeasure_eq_length_add_excess, hex_p]; omega
  have hq_le_n : q.length ≤ n := length_le_of_patLang_sub a0 hstrict.1
  have hall_n : ∀ w : List α, w.length = n → w ∈ patLang α q :=
    fun w hw => hstrict.1 (mem_patLang_of_excess_zero hp hex_p (by omega))
  have hq_ne : q ≠ [] := by
    intro hnil; subst hnil
    rcases hall_n (List.replicate n a0) List.length_replicate with ⟨h, hh⟩
    have hl := congrArg List.length hh; simp [evalPat] at hl; omega
  by_cases hex_q0 : excess q = 0
  · have hq_lt_n : q.length < n := by
      by_contra hge
      have hlen_eq : q.length = n := by omega
      have hsub_qp : patLang α q ⊆ patLang α p := by
        rintro w ⟨h, rfl⟩
        exact mem_patLang_of_excess_zero hp hex_p (by
          have hge_q := evalPat_length_ge h q; omega)
      exact hstrict.2 hsub_qp
    rw [luoMeasure_eq_length_add_excess q, hex_q0, hmu_p]
    omega
  · have hex_q_pos : 1 ≤ excess q := by omega
    have htf_q : IsTerminalFree q :=
      isTerminalFree_of_monochromatic hne
        (hall_n (List.replicate n a0) List.length_replicate)
        (hall_n (List.replicate n a1) List.length_replicate)
    have hq_ge2 : 2 ≤ q.length := length_ge_two_of_excess_pos_tf htf_q hex_q_pos
    cases hq_head : q with
    | nil => exact absurd hq_head hq_ne
    | cons sL q_tail =>
        cases sL with
        | const _ => rw [hq_head] at htf_q; simp [IsTerminalFree] at htf_q
        | var yL =>
            rw [← hq_head]
            have hyL_not : yL ∉ patVars q_tail := by
              refine head_singleton_of_one_zero_word hne (n := n) ?_
              rw [← hq_head]
              exact hall_n (a0 :: List.replicate (n - 1) a1) (by simp; omega)
            have hq_tail_ne : q_tail ≠ [] := by
              intro hnil; rw [hq_head, hnil] at hq_ge2; simp at hq_ge2
            rcases split_last q_tail hq_tail_ne with ⟨P, sR, htail_last⟩
            have htf_sR : ∀ c, sR ≠ Sym.const c := by
              intro c hc
              have hall := (isTerminalFree_iff_no_const q).mp htf_q
              exact hall c (by rw [hq_head, htail_last, hc]; simp)
            cases sR with
            | const c => exact absurd rfl (htf_sR c)
            | var yR =>
                have hq_full : q = (Sym.var yL :: P) ++ [Sym.var yR] := by
                  rw [hq_head, htail_last]; simp
                have hyR_not_full : yR ∉ patVars (Sym.var yL :: P) := by
                  refine last_singleton_of_end_zero_word hne (n := n) ?_
                  rw [← hq_full]
                  exact hall_n (List.replicate (n - 1) a1 ++ [a0]) (by simp; omega)
                have hyR_not_P : yR ∉ patVars P := fun hin =>
                  hyR_not_full (by simp [patVars, hin])
                rcases excess_cons_singleton_var (α := α) (y := yL) (P' := q_tail) hyL_not with
                  ⟨hex1, hmu1⟩
                rcases excess_snoc_singleton_var (α := α) (y := yR) (P' := P) hyR_not_P with
                  ⟨hex2, hmu2⟩
                have hex_P : 1 ≤ excess P := by
                  rw [← hex2, ← htail_last, ← hex1, ← hq_head]; exact hex_q_pos
                have hmu_q : luoMeasure q = luoMeasure P + 2 := by
                  rw [hq_head, hmu1, htail_last, hmu2]
                have htf_P : IsTerminalFree P := by
                  have hall := (isTerminalFree_iff_no_const q).mp htf_q
                  rw [isTerminalFree_iff_no_const]
                  intro c hc; exact hall c (by rw [hq_head, htail_last]; simp [hc])
                have hP_ge2 : 2 ≤ P.length := length_ge_two_of_excess_pos_tf htf_P hex_P
                have hn_ge4 : 4 ≤ n := by
                  have hq_len : q.length = P.length + 2 := by rw [hq_head, htail_last]; simp <;> omega
                  omega
                have hall_factor : ∀ u : List α, u.length = n - 2 → HasPatFactor α P u := by
                  intro u hu_len
                  have hw_mem : (a0 :: u) ++ [a0] ∈ patLang α q :=
                    hall_n ((a0 :: u) ++ [a0]) (by simp [hu_len]; omega)
                  rw [hq_full] at hw_mem
                  rcases hw_mem with ⟨h, hh⟩
                  rw [evalPat_append] at hh
                  simp only [evalPat, evalSym, List.append_nil] at hh
                  cases hvyL : h.toFun yL with
                  | nil => exact absurd hvyL (h.nonempty yL)
                  | cons bL tL =>
                      rcases split_last (h.toFun yR) (h.nonempty yR) with ⟨iR, bR, hvyR⟩
                      have hwrap : (bL :: (tL ++ evalPat h P ++ iR)) ++ [bR] = (a0 :: u) ++ [a0] := by
                        rw [← hh, hvyL, hvyR]; simp [List.append_assoc]
                      rcases append_singleton_inj hwrap with ⟨hcons_eq, _⟩
                      simp only [List.cons.injEq] at hcons_eq
                      exact ⟨h, tL, iR, hcons_eq.2.symm⟩
                rcases exists_avoiding_word_of_excess_pos (α := α) hne P.length P (Nat.le_refl _) htf_P hex_P with
                  ⟨w₀, hw0_len, hw0_av⟩
                have hmuP_lt : luoMeasure P < n - 2 := by
                  by_contra hge
                  have hle : n - 2 ≤ w₀.length := by rw [hw0_len]; omega
                  have htake_len : (w₀.take (n - 2)).length = n - 2 := by
                    rw [List.length_take]; omega
                  have hfac_take : HasPatFactor α P (w₀.take (n - 2)) :=
                    hall_factor (w₀.take (n - 2)) htake_len
                  exact hw0_av (hasPatFactor_of_take hfac_take)
                rw [hmu_q, hmu_p]
                omega

/-- Binary (`Bool`, `Σ = {0, 1}`) specialization of Theorem N5 for all non-empty excess-zero target
    patterns `p` (arbitrary length `|p| ≥ 1`) and **arbitrary** superset patterns `q`. -/
theorem binary_cofinite_all_excess_strict_monotonicity {p q : List (Sym Bool)}
    (hp : p ≠ []) (hex_p : excess p = 0)
    (hstrict : patLang Bool p ⊂ patLang Bool q) :
    luoMeasure q < luoMeasure p :=
  cofinite_all_excess_strict_monotonicity Bool.false_ne_true hp hex_p hstrict

end PatlangInclusionDepth
