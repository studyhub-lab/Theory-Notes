import PatlangInclusionDepth.DeltaOneAllExcess

/- Replayable N11 groundwork: first two positive/sharp families only; this is not the full canonical DeltaTwoAnalysis module. -/
namespace PatlangInclusionDepth

/-! ### 1. Two-Step Slice (`twoStepSlice`) and All-Alphabet Retraction Binarization (`Δ = 2`) -/

/-- Two-step slice `X_α^{(2)}(q) = L_α(q) ∩ α^{|q| + 2}`. -/
def twoStepSlice (α : Type) (q : List (Sym α)) : Set (List α) :=
  { w : List α | w ∈ patLang α q ∧ w.length = q.length + 2 }

theorem shortestSlice_sub_twoStepSlice_of_patLang_sub {α : Type} {p q : List (Sym α)}
    (hlen : p.length = q.length + 2) (hsub : patLang α p ⊆ patLang α q) :
    shortestSlice α p ⊆ twoStepSlice α q := by
  rintro w ⟨hw, hwl⟩
  exact ⟨hsub hw, by omega⟩

/-- **Forward Two-Step Slice Binarization Theorem (`Δ = 2`)**:
    Over every alphabet `α` with `a0 ≠ a1`, `|p| = |q| + 2` and `S_α(p) ⊆ X_α^{(2)}(q)` imply
    `S_Bool(binarizePat a0 p) ⊆ X_Bool^{(2)}(binarizePat a0 q)`. -/
theorem shortestSlice_binarizePat_sub_twoStepSlice {α : Type} [DecidableEq α] {a0 a1 : α}
    (hne : a0 ≠ a1) {p q : List (Sym α)} (hlen : p.length = q.length + 2)
    (hsub : shortestSlice α p ⊆ twoStepSlice α q) :
    shortestSlice Bool (binarizePat a0 p) ⊆ twoStepSlice Bool (binarizePat a0 q) := by
  rintro w₂ ⟨⟨h₂, rfl⟩, hw₂_len⟩
  have hlen_lift : (evalPat (liftSubstFromBool a0 a1 h₂) p).length = p.length := by
    have hm := congrArg List.length (map_toBit_evalPat_lift hne h₂ p)
    simp only [List.length_map, binarizePat_length] at hm hw₂_len
    omega
  have hmem_two : evalPat (liftSubstFromBool a0 a1 h₂) p ∈ twoStepSlice α q :=
    hsub ⟨⟨liftSubstFromBool a0 a1 h₂, rfl⟩, hlen_lift⟩
  rcases hmem_two with ⟨⟨g, hg⟩, _⟩
  refine ⟨⟨pushSubstToBool a0 g, ?_⟩, ?_⟩
  · rw [← map_toBit_evalPat a0 g q, hg, map_toBit_evalPat_lift hne h₂ p]
  · simp only [binarizePat_length] at hw₂_len ⊢ <;> omega

/-! ### 2. Falsification of Over-Strong `Δ = 2` Candidate Bounds -/

private theorem pow2_pos₂ : ∀ k : Nat, 0 < 2 ^ k
  | 0 => by decide
  | k + 1 => by have ih := pow2_pos₂ k; simp [Nat.pow_succ] <;> omega

private theorem pow2_mono₂ : ∀ {a b : Nat}, a ≤ b → 2 ^ a ≤ 2 ^ b := by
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

private theorem le_of_pow2_le₂ {a b : Nat} (h : 2 ^ a ≤ 2 ^ b) : a ≤ b := by
  by_contra hnot
  have hgt : b + 1 ≤ a := by omega
  have hm : 2 ^ (b + 1) ≤ 2 ^ a := pow2_mono₂ hgt
  have hp : 0 < 2 ^ b := pow2_pos₂ b
  simp only [Nat.pow_succ] at hm
  omega

/-- The 4-symbol bordered square pattern `q_sq = y₁ x² y₂` (`|q_sq| = 4`, `#var = 3`, `E = 1`, `μ = 5`). -/
def squareCorePat : List (Sym Bool) :=
  [Sym.var 0, Sym.var 1, Sym.var 1, Sym.var 2]

theorem squareCorePat_stats :
    squareCorePat.length = 4 ∧
    (patVars squareCorePat).card = 3 ∧
    excess squareCorePat = 1 ∧
    luoMeasure squareCorePat = 5 ∧
    IsTerminalFree squareCorePat := by
  refine ⟨rfl, by decide, by decide, by decide, by simp [squareCorePat, IsTerminalFree]⟩

/-- **4-Symbol Square Universal Binary Coverage Lemma**:
    Every binary word `w : List Bool` of length `|w| ≥ 6` belongs to `L_Bool(y₁ x² y₂)`.
    *(Every 4-bit interior window `(b₁, b₂, b₃, b₄)` either contains an adjacent equal pair
    `b₁ = b₂`, `b₂ = b₃`, or `b₃ = b₄`, or alternates `b₁ b₂ b₁ b₂ = (b₁ b₂)²`!)* -/
theorem mem_patLang_squareCorePat_of_len_ge_six {w : List Bool} (hlen : 6 ≤ w.length) :
    w ∈ patLang Bool squareCorePat := by
  cases w with
  | nil => simp at hlen
  | cons b₀ w₁ =>
  cases w₁ with
  | nil => simp at hlen
  | cons b₁ w₂ =>
  cases w₂ with
  | nil => simp at hlen
  | cons b₂ w₃ =>
  cases w₃ with
  | nil => simp at hlen
  | cons b₃ w₄ =>
  cases w₄ with
  | nil => simp at hlen
  | cons b₄ w₅ =>
  cases w₅ with
  | nil => simp at hlen
  | cons b₅ wrest =>
      by_cases h12 : b₁ = b₂
      · subst h12
        refine ⟨{ toFun := fun i =>
                    if i = 0 then [b₀]
                    else if i = 1 then [b₁]
                    else b₃ :: b₄ :: b₅ :: wrest
                  nonempty := fun i => by split_ifs <;> simp }, ?_⟩
        simp [squareCorePat, evalPat, evalSym]
      · by_cases h23 : b₂ = b₃
        · subst h23
          refine ⟨{ toFun := fun i =>
                      if i = 0 then [b₀, b₁]
                      else if i = 1 then [b₂]
                      else b₄ :: b₅ :: wrest
                    nonempty := fun i => by split_ifs <;> simp }, ?_⟩
          simp [squareCorePat, evalPat, evalSym]
        · by_cases h34 : b₃ = b₄
          · subst h34
            refine ⟨{ toFun := fun i =>
                        if i = 0 then [b₀, b₁, b₂]
                        else if i = 1 then [b₃]
                        else b₅ :: wrest
                      nonempty := fun i => by split_ifs <;> simp }, ?_⟩
            simp [squareCorePat, evalPat, evalSym]
          · have h13 : b₃ = b₁ := by
              cases b₁ <;> cases b₂ <;> cases b₃ <;> simp_all
            have h24 : b₄ = b₂ := by
              cases b₂ <;> cases b₃ <;> cases b₄ <;> simp_all
            subst b₃; subst b₄
            refine ⟨{ toFun := fun i =>
                        if i = 0 then [b₀]
                        else if i = 1 then [b₁, b₂]
                        else b₅ :: wrest
                      nonempty := fun i => by split_ifs <;> simp }, ?_⟩
            simp [squareCorePat, evalPat, evalSym]

/-- At `E(q) = 1`, `squareCorePat = y₁ x² y₂` already covers `{0, 1}^6` at `Δ = 2` and therefore
    refutes the candidate bound `HasAffineBound (|q| + 2) (X_Bool^{(2)}(q)) (#var(q) + 2)`. -/
theorem squareCorePat_refutes_var_plus_two_bound :
    (∀ w : List Bool, w.length = 6 → w ∈ twoStepSlice Bool squareCorePat) ∧
    ¬ HasAffineBound 6 (twoStepSlice Bool squareCorePat) ((patVars squareCorePat).card + 2) := by
  have hall6 : ∀ w : List Bool, w.length = 6 → w ∈ twoStepSlice Bool squareCorePat := by
    intro w hw
    exact ⟨mem_patLang_squareCorePat_of_len_ge_six (by omega), hw⟩
  refine ⟨hall6, fun hb => ?_⟩
  let A := shortestWordsFinset (regPatFrom Bool 0 6)
  have hA_sub : ∀ w ∈ A, w ∈ twoStepSlice Bool squareCorePat := by
    intro w hw
    have hs : w ∈ shortestSlice Bool (regPatFrom Bool 0 6) :=
      (mem_shortestWordsFinset_iff _ _).mp hw
    exact hall6 w (hs.2.trans (regPatFrom_length Bool 0 6))
  have hle := hb.2 A hA_sub (shortestWordsFinset_isXor3Closed _)
  rw [shortestWordsFinset_card, patVars_regPatFrom_card, squareCorePat_stats.2.1] at hle
  have hbad : 6 ≤ 5 := le_of_pow2_le₂ hle
  omega

private theorem evalPat_replicate_const {α : Type} (h : GroundSubst α) (c : α) :
    ∀ k : Nat, evalPat h (List.replicate k (Sym.const c)) = List.replicate k c
  | 0 => rfl
  | k + 1 => by simp [List.replicate, evalPat, evalSym, evalPat_replicate_const h c k]

private theorem patVars_replicate_const {α : Type} (c : α) :
    ∀ k : Nat, patVars (List.replicate k (Sym.const c)) = ∅
  | 0 => rfl
  | k + 1 => by simp [List.replicate, patVars, patVars_replicate_const c k]

private theorem patVars_replicate_var {α : Type} (v : Nat) :
    ∀ k : Nat, patVars (List.replicate (k + 1) (Sym.var v : Sym α)) = {v}
  | 0 => by simp [List.replicate, patVars]
  | k + 1 => by
      change insert v (patVars (List.replicate (k+1) (Sym.var v : Sym α))) = {v}
      rw [patVars_replicate_var (α:=α) v k]
      simp

private theorem isTerminalFree_append {α : Type} :
    ∀ (p₁ p₂ : List (Sym α)), IsTerminalFree p₁ → IsTerminalFree p₂ → IsTerminalFree (p₁ ++ p₂)
  | [], _, _, h2 => h2
  | Sym.const _ :: _, _, h1, _ => by simp [IsTerminalFree] at h1
  | Sym.var _ :: rest, p₂, h1, h2 => by
      simp only [IsTerminalFree] at h1
      simpa [IsTerminalFree] using isTerminalFree_append rest p₂ h1 h2

private theorem isTerminalFree_regPatFrom (α : Type) :
    ∀ (base n : Nat), IsTerminalFree (regPatFrom α base n)
  | _, 0 => trivial
  | base, n + 1 => by simpa [regPatFrom, IsTerminalFree] using isTerminalFree_regPatFrom α (base + 1) n

private theorem isTerminalFree_replicate_var (α : Type) (v : Nat) :
    ∀ k : Nat, IsTerminalFree (List.replicate k (Sym.var v : Sym α))
  | 0 => trivial
  | k + 1 => by simpa [List.replicate, IsTerminalFree] using isTerminalFree_replicate_var α v k

private theorem countEq_sym_ge_two_of_two_copies {α : Type} [DecidableEq α]
    (A B C : List (Sym α)) (s : Sym α) :
    2 ≤ countEq s (A ++ (s :: B) ++ (s :: B) ++ C) := by
  simp only [countEq_append, countEq, ↓reduceIte]
  omega

private theorem countEq_regPatFrom_six_pad {s : Sym Bool} {padTok : Sym Bool}
    (hs_ne : s ≠ padTok) (k : Nat) :
    countEq s (regPatFrom Bool 0 6 ++ List.replicate k padTok) ≤ 1 := by
  have hpad0 : ∀ m : Nat, countEq s (List.replicate m padTok) = 0 := by
    intro m
    induction m with
    | zero => rfl
    | succ m' ih => simp [List.replicate, countEq, hs_ne.symm, ih]
  rw [countEq_append, hpad0 k, Nat.add_zero]
  have hnd : (regPatFrom Bool 0 6).Nodup := nodup_regPatFrom Bool 0 6
  have hle_nd : ∀ l : List (Sym Bool), l.Nodup → countEq s l ≤ 1 := by
    intro l
    induction l with
    | nil => intros; simp [countEq]
    | cons a rest ih =>
        intro hndl
        rw [List.nodup_cons] at hndl
        by_cases has : a = s
        · subst has
          have h0 : ∀ r : List (Sym Bool), a ∉ r → countEq a r = 0 := by
            intro r
            induction r with
            | nil => intros; rfl
            | cons x xr ihr =>
                intro hna
                simp only [List.mem_cons, not_or] at hna
                simp [countEq, Ne.symm hna.1, ihr hna.2]
          simp [countEq, h0 rest hndl.1]
        · simp [countEq, has, ih hndl.2]
  exact hle_nd _ hnd

private theorem prefix_len_ge_six_of_first_padTok {u v : List (Sym Bool)} {padTok : Sym Bool}
    {k : Nat}
    (hpad_not : ∀ i < 6, Sym.var i ≠ padTok)
    (heq : u ++ (padTok :: v) = regPatFrom Bool 0 6 ++ List.replicate k padTok) :
    6 ≤ u.length := by
  cases u with
  | nil =>
      simp only [regPatFrom, List.nil_append, List.cons_append, List.cons.injEq] at heq
      exact absurd heq.1.symm (hpad_not 0 (by omega))
  | cons a1 u1 =>
  cases u1 with
  | nil =>
      simp only [regPatFrom, List.cons_append, List.nil_append, List.cons.injEq] at heq
      exact absurd heq.2.1.symm (hpad_not 1 (by omega))
  | cons a2 u2 =>
  cases u2 with
  | nil =>
      simp only [regPatFrom, List.cons_append, List.nil_append, List.cons.injEq] at heq
      exact absurd heq.2.2.1.symm (hpad_not 2 (by omega))
  | cons a3 u3 =>
  cases u3 with
  | nil =>
      simp only [regPatFrom, List.cons_append, List.nil_append, List.cons.injEq] at heq
      exact absurd heq.2.2.2.1.symm (hpad_not 3 (by omega))
  | cons a4 u4 =>
  cases u4 with
  | nil =>
      simp only [regPatFrom, List.cons_append, List.nil_append, List.cons.injEq] at heq
      exact absurd heq.2.2.2.2.1.symm (hpad_not 4 (by omega))
  | cons a5 u5 =>
  cases u5 with
  | nil =>
      simp only [regPatFrom, List.cons_append, List.nil_append, List.cons.injEq] at heq
      exact absurd heq.2.2.2.2.2.1.symm (hpad_not 5 (by omega))
  | cons _ _ =>
      simp

private theorem applyMorph_length_ge {α : Type} (φ : PatMorph α) :
    ∀ q : List (Sym α), q.length ≤ (applyMorph φ q).length
  | [] => by simp [applyMorph]
  | Sym.const _ :: rest => by
      have ih := applyMorph_length_ge φ rest
      simp [applyMorph, applyMorphSym] <;> omega
  | Sym.var x :: rest => by
      have ih := applyMorph_length_ge φ rest
      have hx := List.length_pos_iff.mpr (φ.nonempty x)
      simp only [List.length_cons, applyMorph, applyMorphSym, List.length_append]
      omega

/-- **Infinite Constant-Padded `Δ = 2` Tightness Family Refuting `#var(p) ≤ #var(q) + 2` for All `E(q) ≥ 1`**:
    For **every** `k : Nat`, `p_k = x₀ ⋯ x₅ 0^k` and `q_k = y₁ x² y₂ 0^k` satisfy:
    - `|p_k| = |q_k| + 2` (`Δ = 2`), `E(p_k) = k`, and `E(q_k) = k + 1` (covering **every** `E(q) ≥ 1`);
    - `#var(p_k) = #var(q_k) + 3` and `μ(p_k) = μ(q_k) + 1`;
    - `L_Bool(p_k) ⊂ L_Bool(q_k)` strictly and `¬ IsMorphic q_k p_k`. -/
theorem delta_two_const_padded_tight_family (k : Nat) :
    let p_k := regPatFrom Bool 0 6 ++ List.replicate k (Sym.const false)
    let q_k := squareCorePat ++ List.replicate k (Sym.const false)
    p_k.length = q_k.length + 2 ∧
    excess p_k = k ∧
    excess q_k = k + 1 ∧
    (patVars p_k).card = (patVars q_k).card + 3 ∧
    patLang Bool p_k ⊂ patLang Bool q_k ∧
    ¬ IsMorphic q_k p_k ∧
    luoMeasure p_k = luoMeasure q_k + 1 := by
  dsimp only
  let p_k := regPatFrom Bool 0 6 ++ List.replicate k (Sym.const false)
  let q_k := squareCorePat ++ List.replicate k (Sym.const false)
  have hp_len : p_k.length = 6 + k := by simp [p_k]
  have hq_len : q_k.length = 4 + k := by simp [q_k, squareCorePat] <;> omega
  have hp_vars : (patVars p_k).card = 6 := by
    simp [p_k, patVars_append, patVars_replicate_const, patVars_regPatFrom_card]
  have hq_vars : (patVars q_k).card = 3 := by
    simp [q_k, patVars_append, patVars_replicate_const, squareCorePat_stats.2.1]
  have hp_ex : excess p_k = k := by unfold excess <;> omega
  have hq_ex : excess q_k = k + 1 := by unfold excess <;> omega
  have hsub : patLang Bool p_k ⊆ patLang Bool q_k := by
    rintro w ⟨h, rfl⟩
    rw [evalPat_append, evalPat_replicate_const]
    have hu_len : 6 ≤ (evalPat h (regPatFrom Bool 0 6)).length := by
      have hge := evalPat_length_ge h (regPatFrom Bool 0 6)
      simpa [regPatFrom_length] using hge
    rcases mem_patLang_squareCorePat_of_len_ge_six hu_len with ⟨g, hg⟩
    refine ⟨g, ?_⟩
    rw [evalPat_append, evalPat_replicate_const, hg]
  have hstrict : patLang Bool p_k ⊂ patLang Bool q_k := by
    refine ⟨hsub, fun hrev => ?_⟩
    have hle := length_le_of_patLang_sub false hrev
    omega
  have hnot_morph : ¬ IsMorphic q_k p_k := by
    rintro ⟨φ, hφ⟩
    cases hφ1 : φ.toFun 1 with
    | nil => exact φ.nonempty 1 hφ1
    | cons s₁ r₁ =>
        have hshape : applyMorph φ q_k =
            φ.toFun 0 ++ (s₁ :: r₁) ++ (s₁ :: r₁) ++
              (φ.toFun 2 ++ applyMorph φ (List.replicate k (Sym.const false))) := by
          simp [q_k, squareCorePat, applyMorph_append, applyMorph, applyMorphSym, hφ1,
            List.append_assoc]
        have hc_ge2 : 2 ≤ countEq s₁ p_k := by
          rw [← hφ, hshape]
          exact countEq_sym_ge_two_of_two_copies _ _ _ s₁
        have hs₁_eq : s₁ = Sym.const false := by
          by_contra hs_ne
          have hle1 := countEq_regPatFrom_six_pad hs_ne k
          change countEq s₁ p_k ≤ 1 at hle1
          omega
        subst hs₁_eq
        have heq_p : φ.toFun 0 ++ (Sym.const false :: (r₁ ++ (Sym.const false :: r₁) ++
            (φ.toFun 2 ++ applyMorph φ (List.replicate k (Sym.const false))))) = p_k := by
          rw [← hφ, hshape]; simp [List.append_assoc]
        have h0_ge6 : 6 ≤ (φ.toFun 0).length :=
          prefix_len_ge_six_of_first_padTok (fun _ _ => by simp) heq_p
        have htail_ge : 3 + k ≤ ((Sym.var 1 :: Sym.var 1 :: Sym.var 2 ::
            List.replicate k (Sym.const false))).length := by simp <;> omega
        have htail_morph_ge := applyMorph_length_ge φ
          (Sym.var 1 :: Sym.var 1 :: Sym.var 2 :: List.replicate k (Sym.const false))
        have htot_len : (applyMorph φ q_k).length =
            (φ.toFun 0).length +
              (applyMorph φ (Sym.var 1 :: Sym.var 1 :: Sym.var 2 ::
                List.replicate k (Sym.const false))).length := by
          simp [q_k, squareCorePat, applyMorph_append, applyMorph, applyMorphSym] <;> omega
        rw [hφ] at htot_len
        omega
  have hlen : p_k.length = q_k.length+2 := by omega
  have hv : (patVars p_k).card = (patVars q_k).card+3 := by omega
  refine ⟨hlen, hp_ex, hq_ex, hv, hstrict, hnot_morph, ?_⟩
  rw [luoMeasure_eq_length_add_excess p_k, luoMeasure_eq_length_add_excess q_k]
  omega

/-- **Infinite Terminal-Free `Δ = 2` Tightness Family Refuting `#var(p) ≤ #var(q) + 2` for All `E(q) ≥ 1`**:
    For **every** `k : Nat`, the completely terminal-free patterns
    `p_k^tf = x₀ ⋯ x₅ v^{k+1}` and `q_k^tf = y₁ x² y₂ u^{k+1}` satisfy:
    - `IsTerminalFree p_k^tf ∧ IsTerminalFree q_k^tf`;
    - `|p_k^tf| = |q_k^tf| + 2` (`Δ = 2`), `E(p_k^tf) = k`, and `E(q_k^tf) = k + 1`
      (in particular, for every `k ≥ 1`, `E(p_k^tf) ≥ 1` and `E(q_k^tf) ≥ 2`!);
    - `#var(p_k^tf) = #var(q_k^tf) + 3` and `μ(p_k^tf) = μ(q_k^tf) + 1`;
    - `L_Bool(p_k^tf) ⊂ L_Bool(q_k^tf)` strictly and `¬ IsMorphic q_k^tf p_k^tf`. -/
theorem delta_two_terminal_free_tight_family (k : Nat) :
    let p_tf := regPatFrom Bool 0 6 ++ List.replicate (k + 1) (Sym.var 6)
    let q_tf := squareCorePat ++ List.replicate (k + 1) (Sym.var 3)
    IsTerminalFree p_tf ∧
    IsTerminalFree q_tf ∧
    p_tf.length = q_tf.length + 2 ∧
    excess p_tf = k ∧
    excess q_tf = k + 1 ∧
    (patVars p_tf).card = (patVars q_tf).card + 3 ∧
    patLang Bool p_tf ⊂ patLang Bool q_tf ∧
    ¬ IsMorphic q_tf p_tf ∧
    luoMeasure p_tf = luoMeasure q_tf + 1 := by
  dsimp only
  let p_tf := regPatFrom Bool 0 6 ++ List.replicate (k + 1) (Sym.var 6)
  let q_tf := squareCorePat ++ List.replicate (k + 1) (Sym.var 3)
  have htf_p : IsTerminalFree p_tf :=
    isTerminalFree_append _ _ (isTerminalFree_regPatFrom Bool 0 6)
      (isTerminalFree_replicate_var Bool 6 (k + 1))
  have htf_q : IsTerminalFree q_tf :=
    isTerminalFree_append _ _ squareCorePat_stats.2.2.2.2
      (isTerminalFree_replicate_var Bool 3 (k + 1))
  have hp_len : p_tf.length = 7 + k := by simp [p_tf] <;> omega
  have hq_len : q_tf.length = 5 + k := by simp [q_tf, squareCorePat] <;> omega
  have hp_vars : (patVars p_tf).card = 7 := by
    have hdisj : Disjoint (patVars (regPatFrom Bool 0 6)) ({6} : Finset Nat) := by
      rw [Finset.disjoint_right]
      intro x hx
      have h6 : x = 6 := Finset.mem_singleton.mp hx
      subst h6
      rw [mem_patVars_regPatFrom] <;> omega
    dsimp [p_tf]
    rw [patVars_append, patVars_replicate_var, Finset.card_union_of_disjoint hdisj,
        patVars_regPatFrom_card]
    simp
  have hq_vars : (patVars q_tf).card = 4 := by
    have h3_not : (3 : Nat) ∉ patVars squareCorePat := by decide
    have hdisj : Disjoint (patVars squareCorePat) ({3} : Finset Nat) := by
      simp [h3_not]
    dsimp [q_tf]
    rw [patVars_append, patVars_replicate_var, Finset.card_union_of_disjoint hdisj,
        squareCorePat_stats.2.1]
    simp
  have hp_ex : excess p_tf = k := by unfold excess <;> omega
  have hq_ex : excess q_tf = k + 1 := by unfold excess <;> omega
  have hsub : patLang Bool p_tf ⊆ patLang Bool q_tf := by
    rintro w ⟨h, rfl⟩
    rw [evalPat_append]
    have hu_len : 6 ≤ (evalPat h (regPatFrom Bool 0 6)).length := by
      have hge := evalPat_length_ge h (regPatFrom Bool 0 6)
      simpa [regPatFrom_length] using hge
    rcases mem_patLang_squareCorePat_of_len_ge_six hu_len with ⟨g₀, hg₀⟩
    let g : GroundSubst Bool :=
      { toFun := fun u => if u = 3 then h.toFun 6 else g₀.toFun u
        nonempty := fun u => by split_ifs <;> first | exact h.nonempty 6 | exact g₀.nonempty u }
    refine ⟨g, ?_⟩
    have hc_sq : evalPat g squareCorePat = evalPat g₀ squareCorePat :=
      evalPat_congr_on_vars (fun u hu => by
        have hu3 : u ≠ 3 := by
          intro heq; subst heq
          have hnot : (3 : Nat) ∉ patVars squareCorePat := by decide
          exact hnot hu
        simp [g, hu3])
    have hc_rep : ∀ m : Nat,
        evalPat g (List.replicate m (Sym.var 3)) = evalPat h (List.replicate m (Sym.var 6)) := by
      intro m
      induction m with
      | zero => rfl
      | succ m' ih => simp [List.replicate, evalPat, evalSym, g, ih]
    rw [evalPat_append, hc_sq, hg₀, hc_rep (k + 1)]
  have hstrict : patLang Bool p_tf ⊂ patLang Bool q_tf := by
    refine ⟨hsub, fun hrev => ?_⟩
    have hle := length_le_of_patLang_sub false hrev
    omega
  have hnot_morph : ¬ IsMorphic q_tf p_tf := by
    rintro ⟨φ, hφ⟩
    cases hφ1 : φ.toFun 1 with
    | nil => exact φ.nonempty 1 hφ1
    | cons s₁ r₁ =>
        have hshape : applyMorph φ q_tf =
            φ.toFun 0 ++ (s₁ :: r₁) ++ (s₁ :: r₁) ++
              (φ.toFun 2 ++ applyMorph φ (List.replicate (k + 1) (Sym.var 3))) := by
          simp [q_tf, squareCorePat, applyMorph_append, applyMorph, applyMorphSym, hφ1,
            List.append_assoc]
        have hc_ge2 : 2 ≤ countEq s₁ p_tf := by
          rw [← hφ, hshape]
          exact countEq_sym_ge_two_of_two_copies _ _ _ s₁
        have hs₁_eq : s₁ = Sym.var 6 := by
          by_contra hs_ne
          have hle1 := countEq_regPatFrom_six_pad hs_ne (k + 1)
          change countEq s₁ p_tf ≤ 1 at hle1
          omega
        subst hs₁_eq
        have heq_p : φ.toFun 0 ++ (Sym.var 6 :: (r₁ ++ (Sym.var 6 :: r₁) ++
            (φ.toFun 2 ++ applyMorph φ (List.replicate (k + 1) (Sym.var 3))))) = p_tf := by
          rw [← hφ, hshape]; simp [List.append_assoc]
        have h0_ge6 : 6 ≤ (φ.toFun 0).length :=
          prefix_len_ge_six_of_first_padTok
            (fun i hi heq => by cases heq <;> omega) heq_p
        have htail_morph_ge := applyMorph_length_ge φ
          (Sym.var 1 :: Sym.var 1 :: Sym.var 2 :: List.replicate (k + 1) (Sym.var 3))
        have htail_len : ((Sym.var 1 : Sym Bool) :: Sym.var 1 :: Sym.var 2 ::
            List.replicate (k + 1) (Sym.var 3)).length = 4 + k := by simp <;> omega
        have htot_len : (applyMorph φ q_tf).length =
            (φ.toFun 0).length +
              (applyMorph φ (Sym.var 1 :: Sym.var 1 :: Sym.var 2 ::
                List.replicate (k + 1) (Sym.var 3))).length := by
          simp [q_tf, squareCorePat, applyMorph_append, applyMorph, applyMorphSym] <;> omega
        rw [hφ] at htot_len
        omega
  have hlen : p_tf.length = q_tf.length+2 := by omega
  have hv : (patVars p_tf).card = (patVars q_tf).card+3 := by omega
  refine ⟨htf_p, htf_q, hlen, hp_ex, hq_ex, hv, hstrict, hnot_morph, ?_⟩
  rw [luoMeasure_eq_length_add_excess p_tf, luoMeasure_eq_length_add_excess q_tf]
  omega

end PatlangInclusionDepth
