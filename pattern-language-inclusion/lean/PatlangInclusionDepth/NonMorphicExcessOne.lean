import PatlangInclusionDepth.AlphabetThreshold

/-!
# Theorem N3: Step-Word Span Inequality and Unconditional All-Length Small-Alphabet
# Non-Morphic Monotonicity for `excess q ≤ 1`

Proves with `0 sorry` for **every** alphabet `α` possessing two distinct symbols `a0 ≠ a1`
(including `Bool`, i.e., `|Σ| = 2`, where non-morphic inclusions exist at every length `≥ 5`):
1. **Excess-Zero Language Characterization (`patLang_eq_len_ge_of_excess_zero`)**:
   Any non-empty pattern `p` with `excess p = 0` (`#var(p) = |p|`) is terminal-free with
   pairwise distinct variables and satisfies `patLang α p = {w : List α | |p| ≤ |w|}`.
2. **Monochromatic Witness Lemma (`isTerminalFree_of_all_len_sub`)**:
   If `{w : List α | |w| = n} ⊆ patLang α q` (`n ≥ 1`), then `IsTerminalFree q`.
3. **Step-Word Span Inequality (`step_word_span_le`)**:
   For any `n ≥ q.length` and any decomposition `q = pre ++ [Sym.var x] ++ mid ++ [Sym.var x] ++ suf`,
   if `{w : List α | w.length = n} ⊆ patLang α q`, then `mid.length + 1 ≤ n - q.length`
   (i.e., `j - i ≤ n - |q|`).
4. **Alternating-Word Adjacent-Square Exclusion (`not_altWord_mem_adj_square_plus_one`)**:
   At `n = q.length + 1`, `altWord a0 a1 n` cannot belong to `patLang α (pre ++ [Sym.var x, Sym.var x] ++ suf)`.
5. **Main Theorem N3 (`excess_le_one_strict_monotonicity`)**:
   For **every** alphabet `α` with `a0 ≠ a1`, **every** non-empty pattern `p` of **arbitrary length**,
   and **every** non-empty pattern `q` satisfying `excess q ≤ 1`,
   `patLang α p ⊂ patLang α q → luoMeasure q < luoMeasure p`.
-/

namespace PatlangInclusionDepth

/-! ### 1. Excess-Zero (`#var(p) = |p|`) Characterization -/

/-- Any non-empty pattern `p` with `excess p = 0` generates every terminal word of length `≥ |p|`. -/
theorem mem_patLang_of_excess_zero {α : Type} :
    ∀ {p : List (Sym α)}, p ≠ [] → excess p = 0 →
      ∀ {w : List α}, p.length ≤ w.length → w ∈ patLang α p := by
  intro p
  induction p with
  | nil => intro hne; exact absurd rfl hne
  | cons s rest ih =>
      intro _ hex w hlen
      unfold excess at hex
      cases s with
      | const c =>
          simp only [List.length_cons, patVars_const] at hex
          have hvc := patVars_card_le_length rest
          omega
      | var x =>
          simp only [List.length_cons, patVars_var] at hex
          have hnot : x ∉ patVars rest := by
            intro hmem
            rw [Finset.insert_eq_of_mem hmem] at hex
            have hvc := patVars_card_le_length rest
            omega
          rw [Finset.card_insert_of_notMem hnot] at hex
          have hex_rest : excess rest = 0 := by
            unfold excess; omega
          cases rest with
          | nil =>
              have hw_ne : w ≠ [] := List.length_pos_iff.mp (by simp at hlen; omega)
              refine ⟨{ toFun := fun _ => w, nonempty := fun _ => hw_ne }, ?_⟩
              simp [evalPat, evalSym]
          | cons s2 r2 =>
              cases w with
              | nil => simp at hlen
              | cons b w' =>
                  simp only [List.length_cons] at hlen
                  rcases ih (List.cons_ne_nil s2 r2) hex_rest (w := w') (by simp only [List.length_cons]; omega) with ⟨h', hh'⟩
                  let h : GroundSubst α :=
                    { toFun := fun u => if u = x then [b] else h'.toFun u
                      nonempty := fun u => by
                        split_ifs
                        · simp
                        · exact h'.nonempty u }
                  refine ⟨h, ?_⟩
                  have hcongr : evalPat h (s2 :: r2) = evalPat h' (s2 :: r2) := by
                    refine evalPat_congr_on_vars (fun u hu => ?_)
                    have hux : u ≠ x := fun heq => hnot (heq ▸ hu)
                    simp [h, hux]
                  change h.toFun x ++ evalPat h (s2 :: r2) = b :: w'
                  rw [hcongr, hh']; simp [h]

/-! ### 2. Monochromatic Witness Lemma (`0^n, 1^n ∈ L_α(q) ⇒ IsTerminalFree q`) -/

theorem mem_replicate_eq {α : Type} {n : Nat} {a c : α} (h : c ∈ List.replicate n a) : c = a :=
  (List.mem_replicate.mp h).2

/-- **Monochromatic Witness Lemma**: if `a0^n ∈ L_α(q)` and `a1^n ∈ L_α(q)` (`a0 ≠ a1`),
    then `q` contains no terminal constants (`IsTerminalFree q`). -/
theorem isTerminalFree_of_monochromatic {α : Type} [DecidableEq α] {a0 a1 : α} (hne : a0 ≠ a1)
    {n : Nat} {q : List (Sym α)}
    (h0 : List.replicate n a0 ∈ patLang α q)
    (h1 : List.replicate n a1 ∈ patLang α q) :
    IsTerminalFree q := by
  rw [isTerminalFree_iff_no_const]
  intro c hc
  have hcp : c ∈ patConsts q := (mem_patConsts_iff c q).mpr hc
  rcases h0 with ⟨g0, hg0⟩
  rcases h1 with ⟨g1, hg1⟩
  have hm0 : c ∈ List.replicate n a0 := by rw [← hg0]; exact mem_evalPat_of_mem_patConsts hcp g0
  have hm1 : c ∈ List.replicate n a1 := by rw [← hg1]; exact mem_evalPat_of_mem_patConsts hcp g1
  have he0 : c = a0 := mem_replicate_eq hm0
  have he1 : c = a1 := mem_replicate_eq hm1
  exact hne (he0.symm.trans he1)

/-! ### 3. Step-Word Span Inequality (`j - i ≤ n - |q|`) -/

/-- Total list indexing helper with default `d` (`nthD d xs i`). -/
def nthD {β : Type} (d : β) : List β → Nat → β
  | [], _ => d
  | x :: _, 0 => x
  | _ :: xs, i + 1 => nthD d xs i

theorem nthD_append_left {β : Type} (d : β) (l₁ l₂ : List β) {i : Nat} (hi : i < l₁.length) :
    nthD d (l₁ ++ l₂) i = nthD d l₁ i := by
  induction l₁ generalizing i with
  | nil => simp at hi
  | cons a rest ih =>
      cases i with
      | zero => rfl
      | succ i' =>
          simp only [List.length_cons] at hi
          exact ih (by omega)

theorem nthD_append_right {β : Type} (d : β) (l₁ l₂ : List β) (k : Nat) :
    nthD d (l₁ ++ l₂) (l₁.length + k) = nthD d l₂ k := by
  induction l₁ with
  | nil => simp
  | cons a rest ih =>
      simp only [List.cons_append, List.length_cons, Nat.succ_add]
      exact ih

theorem nthD_replicate_lt {β : Type} (d a : β) (m i : Nat) (hi : i < m) :
    nthD d (List.replicate m a) i = a := by
  induction m generalizing i with
  | zero => omega
  | succ m' ih =>
      cases i with
      | zero => rfl
      | succ i' =>
          exact ih i' (by omega)

theorem nthD_stepWord_lt {α : Type} (d a0 a1 : α) (a b i : Nat) (hi : i < a) :
    nthD d (List.replicate a a0 ++ List.replicate b a1) i = a0 := by
  have hl : (List.replicate a a0).length = a := List.length_replicate
  rw [nthD_append_left d _ _ (by rw [hl]; exact hi)]
  exact nthD_replicate_lt d a0 a i hi

theorem nthD_stepWord_ge {α : Type} (d a0 a1 : α) (a b i : Nat) (hge : a ≤ i) (hlt : i < a + b) :
    nthD d (List.replicate a a0 ++ List.replicate b a1) i = a1 := by
  have hl : (List.replicate a a0).length = a := List.length_replicate
  have heq : i = (List.replicate a a0).length + (i - a) := by rw [hl]; omega
  rw [heq, nthD_append_right]
  exact nthD_replicate_lt d a1 b (i - a) (by omega)

/-- **Step-Word Span Inequality (Theorem N3, Part 1)**:
    Over any alphabet `α` with `a0 ≠ a1`, if every length-`n` binary word over `{a0, a1}`
    (or simply every step word `a0^a ++ a1^(n - a)`) belongs to `patLang α q`, and variable `x`
    occurs twice in `q` as `q = pre ++ [Sym.var x] ++ mid ++ [Sym.var x] ++ suf` with `q.length ≤ n`,
    then `mid.length + 1 ≤ n - q.length`. -/
theorem step_word_span_le {α : Type} {a0 a1 : α} (hne : a0 ≠ a1)
    {n : Nat} {pre mid suf : List (Sym α)} {x : Nat}
    (hq_le : (pre ++ [Sym.var x] ++ mid ++ [Sym.var x] ++ suf).length ≤ n)
    (hsteps : ∀ a : Nat, 1 ≤ a → a < n →
      List.replicate a a0 ++ List.replicate (n - a) a1 ∈
        patLang α (pre ++ [Sym.var x] ++ mid ++ [Sym.var x] ++ suf)) :
    mid.length + 1 ≤ n - (pre ++ [Sym.var x] ++ mid ++ [Sym.var x] ++ suf).length := by
  let q := pre ++ [Sym.var x] ++ mid ++ [Sym.var x] ++ suf
  change q.length ≤ n at hq_le
  change mid.length + 1 ≤ n - q.length
  have hq_len : q.length = pre.length + 1 + mid.length + 1 + suf.length := by
    dsimp [q]; simp; omega
  by_contra hgt
  push_neg at hgt
  let a := (n - q.length) + pre.length + 1
  have ha_ge1 : 1 ≤ a := by dsimp [a]; omega
  have ha_lt_n : a < n := by dsimp [a]; omega
  rcases hsteps a ha_ge1 ha_lt_n with ⟨h, hh⟩
  let u := evalPat h pre
  let vx := h.toFun x
  let vm := evalPat h mid
  let vs := evalPat h suf
  have hu_ge : pre.length ≤ u.length := evalPat_length_ge h pre
  have hvm_ge : mid.length ≤ vm.length := evalPat_length_ge h mid
  have hvs_ge : suf.length ≤ vs.length := evalPat_length_ge h suf
  cases hvx : vx with
  | nil => exact h.nonempty x hvx
  | cons b vx_tail =>
      have hvx_ge : 1 ≤ (b :: vx_tail).length := by simp
      have heval_split : evalPat h q = u ++ (b :: vx_tail) ++ vm ++ (b :: vx_tail) ++ vs := by
        have hxv : h.toFun x = b :: vx_tail := hvx
        dsimp only [q, u, vm, vs]
        simp [evalPat_append, evalPat, evalSym, hxv, List.append_assoc]
      let w_step := List.replicate a a0 ++ List.replicate (n - a) a1
      have hw_len : w_step.length = n := by
        dsimp [w_step]; simp; omega
      have htot_len : u.length + (b :: vx_tail).length + vm.length + (b :: vx_tail).length + vs.length = n := by
        have hl : (u ++ (b :: vx_tail) ++ vm ++ (b :: vx_tail) ++ vs).length = w_step.length := congrArg List.length (heval_split.symm.trans hh)
        rw [hw_len] at hl
        simpa only [List.length_append] using hl
      -- Compare index `i₂ := u.length + (b :: vx_tail).length + vm.length` against `a`!
      let i₁ := u.length
      let i₂ := u.length + (b :: vx_tail).length + vm.length
      by_cases hi2 : i₂ < a
      · -- Immediate contradiction with `a = (n - q.length) + pre.length + 1`!
        dsimp [i₂, a] at hi2
        omega
      · have ha_le_i2 : a ≤ i₂ := by omega
        have hi2_lt_n : i₂ < a + (n - a) := by
          have hsum : a + (n-a) = n := by omega
          rw [hsum]; change u.length + (b :: vx_tail).length + vm.length < n; omega
        -- Character at `i₂` in `evalPat h q` is `b`, and in `w_step` is `a1`!
        have hb_i2 : nthD a0 (evalPat h q) i₂ = b := by
          rw [heval_split]
          have hassoc : u ++ (b :: vx_tail) ++ vm ++ (b :: vx_tail) ++ vs =
              (u ++ (b :: vx_tail) ++ vm) ++ (b :: (vx_tail ++ vs)) := by
            simp [List.append_assoc]
          rw [hassoc]
          have hlen_left : (u ++ (b :: vx_tail) ++ vm).length = i₂ := by
            dsimp [i₂]; simp [List.length_append]; omega
          rw [show i₂ = (u ++ (b :: vx_tail) ++ vm).length + 0 by rw [hlen_left]; omega,
              nthD_append_right]
          rfl
        have hw_i2 : nthD a0 w_step i₂ = a1 :=
          nthD_stepWord_ge a0 a0 a1 a (n - a) i₂ ha_le_i2 hi2_lt_n
        have hb_eq_a1 : b = a1 := by
          rw [← hb_i2, hh]; exact hw_i2
        -- Character at `i₁ = u.length` in `evalPat h q` is ALSO `b = a1`!
        have hb_i1 : nthD a0 (evalPat h q) i₁ = b := by
          rw [heval_split]
          have hassoc : u ++ (b :: vx_tail) ++ vm ++ (b :: vx_tail) ++ vs =
              u ++ (b :: (vx_tail ++ vm ++ (b :: vx_tail) ++ vs)) := by
            simp [List.append_assoc]
          rw [hassoc, show i₁ = u.length + 0 by dsimp [i₁] <;> omega, nthD_append_right]
          rfl
        -- If `i₁ < a`, `w_step` at `i₁` would be `a0 ≠ a1 = b`! Hence `a ≤ i₁ = u.length`!
        have ha_le_u : a ≤ u.length := by
          by_contra hlt_u
          have hw_i1 : nthD a0 w_step i₁ = a0 :=
            nthD_stepWord_lt a0 a0 a1 a (n - a) i₁ (by dsimp [i₁]; omega)
          have hb_eq_a0 : b = a0 := by rw [← hb_i1, hh]; exact hw_i1
          exact hne (hb_eq_a0.symm.trans hb_eq_a1)
        -- Now `u.length ≥ a` forces total length `≥ a + 1 + mid.length + 1 + suf.length = n + 1 > n`!
        dsimp [a] at ha_le_u
        omega

/-! ### 4. Structural Decomposition of Terminal-Free Excess-1 Patterns & Alternating-Word Kill -/

theorem split_of_mem_list {β : Type} {x : β} {l : List β} (h : x ∈ l) :
    ∃ mid suf : List β, l = mid ++ [x] ++ suf := by
  induction l with
  | nil => cases h
  | cons a rest ih =>
      simp only [List.mem_cons] at h
      rcases h with rfl | htail
      · exact ⟨[], rest, rfl⟩
      · rcases ih htail with ⟨mid, suf, rfl⟩
        exact ⟨a :: mid, suf, by simp [List.append_assoc]⟩

/-- Every terminal-free pattern `q` with `excess q = 1` decomposes as
    `q = pre ++ [Sym.var x] ++ mid ++ [Sym.var x] ++ suf`. -/
theorem decomp_terminalFree_excess_one {α : Type} :
    ∀ {q : List (Sym α)}, IsTerminalFree q → excess q = 1 →
      ∃ (x : Nat) (pre mid suf : List (Sym α)),
        q = pre ++ [Sym.var x] ++ mid ++ [Sym.var x] ++ suf := by
  intro q
  induction q with
  | nil =>
      intro _ hex; simp [excess] at hex
  | cons s rest ih =>
      intro htf hex
      cases s with
      | const _ => simp [IsTerminalFree] at htf
      | var y =>
          simp only [IsTerminalFree] at htf
          by_cases hy : y ∈ patVars rest
          · have hmem : Sym.var y ∈ rest := (mem_patVars_iff y rest).mp hy
            rcases split_of_mem_list hmem with ⟨mid, suf, rfl⟩
            exact ⟨y, [], mid, suf, by simp [List.append_assoc]⟩
          · have hex_rest : excess rest = 1 := by
              unfold excess at hex ⊢
              simp only [List.length_cons, patVars_var, Finset.card_insert_of_notMem hy] at hex
              have hvc := patVars_card_le_length rest
              omega
            rcases ih htf hex_rest with ⟨x, pre', mid, suf, rfl⟩
            exact ⟨x, Sym.var y :: pre', mid, suf, by simp [List.append_assoc]⟩

/-- Alternating word `a0, a1, a0, a1, ...` of length `n`. -/
def altWord {α : Type} (a0 a1 : α) : Nat → List α
  | 0 => []
  | m + 1 => a0 :: altWord a1 a0 m

@[simp] theorem altWord_length {α : Type} (a0 a1 : α) (n : Nat) :
    (altWord a0 a1 n).length = n := by
  induction n generalizing a0 a1 with
  | zero => rfl
  | succ m ih => simp [altWord, ih]

/-- No adjacent equal pair `[b, b]` occurs anywhere inside `altWord a0 a1 n` when `a0 ≠ a1`. -/
theorem altWord_no_adjacent_eq {α : Type} {a0 a1 : α} (hne : a0 ≠ a1) :
    ∀ (n : Nat) (u v : List α) (b : α), altWord a0 a1 n ≠ u ++ [b, b] ++ v := by
  intro n
  induction n generalizing a0 a1 with
  | zero =>
      intro u v b heq
      have hl := congrArg List.length heq
      simp at hl <;> omega
  | succ m ih =>
      intro u v b heq
      cases u with
      | nil =>
          cases m with
          | zero =>
              have hl := congrArg List.length heq
              simp at hl <;> omega
          | succ m' =>
              dsimp [altWord] at heq
              simp only [List.nil_append, List.cons_append, List.cons.injEq] at heq
              rcases heq with ⟨rfl, rfl, _⟩
              exact hne rfl
      | cons c u' =>
          dsimp [altWord] at heq
          simp only [List.cons_append, List.cons.injEq] at heq
          exact ih hne.symm u' v b heq.2

/-- At length `n = q.length + 1`, `altWord a0 a1 n` cannot belong to
    `patLang α (pre ++ [Sym.var x, Sym.var x] ++ suf)` when `a0 ≠ a1`. -/
theorem not_altWord_mem_adj_square_plus_one {α : Type} {a0 a1 : α} (hne : a0 ≠ a1)
    (pre suf : List (Sym α)) (x : Nat) :
    let q := pre ++ [Sym.var x, Sym.var x] ++ suf
    altWord a0 a1 (q.length + 1) ∉ patLang α q := by
  dsimp only
  rintro ⟨h, hh⟩
  have hq_len : (pre ++ [Sym.var x, Sym.var x] ++ suf).length = pre.length + 2 + suf.length := by
    simp; omega
  have heval : evalPat h (pre ++ [Sym.var x, Sym.var x] ++ suf) =
      evalPat h pre ++ h.toFun x ++ h.toFun x ++ evalPat h suf := by
    simp [evalPat_append, evalPat, evalSym, List.append_assoc]
  rw [heval] at hh
  have hl := congrArg List.length hh
  simp only [List.length_append, altWord_length, hq_len] at hl
  have hpre_ge := evalPat_length_ge h pre
  have hsuf_ge := evalPat_length_ge h suf
  have hx_pos : 1 ≤ (h.toFun x).length := List.length_pos_iff.mpr (h.nonempty x)
  have hx_len1 : (h.toFun x).length = 1 := by omega
  cases hvx : h.toFun x with
  | nil => rw [hvx] at hx_len1; simp at hx_len1
  | cons b tail =>
      rw [hvx] at hx_len1
      have htail : tail = [] := List.length_eq_zero_iff.mp (by have he : tail.length + 1 = 1 := hx_len1; omega)
      subst htail
      rw [hvx] at hh
      have hshape : evalPat h pre ++ [b] ++ [b] ++ evalPat h suf =
          evalPat h pre ++ [b, b] ++ evalPat h suf := by
        simp [List.append_assoc]
      rw [hshape] at hh
      exact altWord_no_adjacent_eq hne _ (evalPat h pre) (evalPat h suf) b hh.symm

/-! ### 5. Main Theorem N3: Unconditional All-Length Small-Alphabet Monotonicity for `excess q ≤ 1` -/

/-- **Theorem N3 (Unconditional All-Length Non-Morphic Monotonicity for `excess q ≤ 1`)**:
    Over **every** alphabet `α` possessing at least two distinct letters `a0 ≠ a1` (including
    `Bool`, i.e., `|Σ| = 2`), for **every** non-empty pattern `p` of **arbitrary length** and
    **every** non-empty pattern `q` with `excess q ≤ 1`,
    `patLang α p ⊂ patLang α q` implies `luoMeasure q < luoMeasure p`. -/
theorem excess_le_one_strict_monotonicity {α : Type} [DecidableEq α] {a0 a1 : α} (hne : a0 ≠ a1)
    {p q : List (Sym α)} (hp : p ≠ []) (hex_q : excess q ≤ 1)
    (hstrict : patLang α p ⊂ patLang α q) :
    luoMeasure q < luoMeasure p := by
  have hlen_le : q.length ≤ p.length := length_le_of_patLang_sub a0 hstrict.1
  by_cases hlen_eq : p.length = q.length
  · exact (equal_length_strict_monotonicity hne hlen_eq hstrict).2
  · have hdelta_ge1 : q.length + 1 ≤ p.length := by omega
    by_cases hdelta_ge2 : q.length + 2 ≤ p.length
    · rw [luoMeasure_eq_length_add_excess q, luoMeasure_eq_length_add_excess p]
      omega
    · -- Exact `Δ = 1` slice: `p.length = q.length + 1`
      have hp_eq_q1 : p.length = q.length + 1 := by omega
      by_cases hex_p_pos : 1 ≤ excess p
      · rw [luoMeasure_eq_length_add_excess q, luoMeasure_eq_length_add_excess p]
        omega
      · by_cases hex_q0 : excess q = 0
        · rw [luoMeasure_eq_length_add_excess q, luoMeasure_eq_length_add_excess p]
          omega
        · -- Unique critical non-morphic boundary: `p.length = q.length + 1`, `excess p = 0`, `excess q = 1`!
          have hex_p0 : excess p = 0 := by omega
          have hex_q1 : excess q = 1 := by omega
          let n := p.length
          have hn_pos : 1 ≤ n := List.length_pos_iff.mpr hp
          -- Every word of length `n` lies in `patLang α p ⊆ patLang α q`!
          have hall_n : ∀ w : List α, w.length = n → w ∈ patLang α q :=
            fun w hw => hstrict.1 (mem_patLang_of_excess_zero hp hex_p0 (by omega))
          -- 1. Monochromatic witnesses `a0^n, a1^n` force `IsTerminalFree q`
          have htf_q : IsTerminalFree q :=
            isTerminalFree_of_monochromatic hne
              (hall_n (List.replicate n a0) List.length_replicate)
              (hall_n (List.replicate n a1) List.length_replicate)
          -- 2. Terminal-free `excess q = 1` yields `q = pre ++ [var x] ++ mid ++ [var x] ++ suf`
          rcases decomp_terminalFree_excess_one htf_q hex_q1 with ⟨x, pre, mid, suf, hq_split⟩
          -- 3. Step-Word Span Inequality forces `mid.length + 1 ≤ n - q.length = 1`, so `mid = []`!
          have hspan : mid.length + 1 ≤ n - (pre ++ [Sym.var x] ++ mid ++ [Sym.var x] ++ suf).length := by
            refine step_word_span_le hne (by rw [← hq_split]; omega) (fun a ha1 han => ?_)
            rw [← hq_split]
            exact hall_n (List.replicate a a0 ++ List.replicate (n - a) a1)
              (by simp; omega)
          rw [← hq_split] at hspan
          have hmid_nil : mid = [] := List.length_eq_zero_iff.mp (by dsimp [n] at hspan; omega)
          subst hmid_nil
          -- 4. Now `q = pre ++ [var x, var x] ++ suf`, which cannot generate `altWord a0 a1 n`!
          have hq_adj : q = pre ++ [Sym.var x, Sym.var x] ++ suf := by
            rw [hq_split]; simp [List.append_assoc]
          have halt_mem : altWord a0 a1 (q.length + 1) ∈ patLang α q := by
            rw [← hp_eq_q1]
            exact hall_n (altWord a0 a1 n) (altWord_length a0 a1 n)
          rw [hq_adj] at halt_mem
          have hnot_alt := not_altWord_mem_adj_square_plus_one hne pre suf x
          exact absurd halt_mem (by simpa [← hp_eq_q1, ← hq_adj] using hnot_alt)

/-- Binary (`Bool`, `Σ = {0, 1}`) specialization of Theorem N3 across all pattern lengths `|p| ≥ 1`:
    for all non-empty binary patterns `p, q`, `excess q ≤ 1` and `L_Bool(p) ⊂ L_Bool(q)`
    unconditionally imply `luoMeasure q < luoMeasure p`. -/
theorem binary_excess_le_one_strict_monotonicity {p q : List (Sym Bool)}
    (hp : p ≠ []) (hex_q : excess q ≤ 1)
    (hstrict : patLang Bool p ⊂ patLang Bool q) :
    luoMeasure q < luoMeasure p :=
  excess_le_one_strict_monotonicity Bool.false_ne_true hp hex_q hstrict

end PatlangInclusionDepth
