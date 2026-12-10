import PatternTwoGapTightFamilies
import PatternCompressionAudit
namespace PatlangInclusionDepth
open PatternCompressionAudit (mem_twoStepSlice_three_singleton_iff excess_three_singleton_compress)
theorem three_singleton_shortestSlice_sub_iff {α : Type} (a0 : α)
    {p q₁ q₂ : List (Sym α)} {za zb zc : Nat}
    (hab : za ≠ zb) (hac : za ≠ zc) (hbc : zb ≠ zc)
    (hza1 : za ∉ patVars q₁) (hza2 : za ∉ patVars q₂)
    (hzb1 : zb ∉ patVars q₁) (hzb2 : zb ∉ patVars q₂)
    (hzc1 : zc ∉ patVars q₁) (hzc2 : zc ∉ patVars q₂)
    (hlen : p.length = (q₁ ++ [Sym.var za, Sym.var zb, Sym.var zc] ++ q₂).length + 2) :
    shortestSlice α p ⊆ twoStepSlice α (q₁ ++ [Sym.var za, Sym.var zb, Sym.var zc] ++ q₂) ↔
      shortestSlice α (deleteIdx (q₁.length + 2) p) ⊆
        twoStepSlice α (q₁ ++ [Sym.var za, Sym.var zb] ++ q₂) := by
  constructor
  · intro hsub w' hw'
    rcases exists_mem_shortestSlice_deleteIdx a0 p (q₁.length + 2) hw' with ⟨w, hw, rfl⟩
    have hw_len : w.length = (q₁ ++ [Sym.var za, Sym.var zb, Sym.var zc] ++ q₂).length + 2 :=
      hw.2.trans hlen
    exact (mem_twoStepSlice_three_singleton_iff hab hac hbc hza1 hza2 hzb1 hzb2 hzc1 hzc2 hw_len).mp
      (hsub hw)
  · intro hsub' w hw
    have hw_len : w.length = (q₁ ++ [Sym.var za, Sym.var zb, Sym.var zc] ++ q₂).length + 2 :=
      hw.2.trans hlen
    have hw'_mem : deleteIdx (q₁.length + 2) w ∈ shortestSlice α (deleteIdx (q₁.length + 2) p) :=
      deleteIdx_mem_shortestSlice a0 hw
    exact (mem_twoStepSlice_three_singleton_iff hab hac hbc hza1 hza2 hzb1 hzb2 hzc1 hzc2 hw_len).mpr
      (hsub' hw'_mem)

def noThreeAdjTrue {β : Type} (pred : β → Bool) : List β → Prop
  | [] => True
  | [_] => True
  | [_, _] => True
  | a :: b :: c :: rest =>
      (pred a = true → pred b = true → pred c = false) ∧ noThreeAdjTrue pred (b :: c :: rest)

/-- A pattern `q` is 3-singleton-reduced if no three singleton variables of `q` appear consecutively. -/
def HasNoThreeAdjSingletons {α : Type} (q : List (Sym α)) : Prop :=
  noThreeAdjTrue (isSingTok q) q

theorem noThreeAdjTrue_countTrue_le {β : Type} (pred : β → Bool) (l : List β)
    (h : noThreeAdjTrue pred l) :
    countTrue pred l ≤ 2 * countFalse pred l + 2 := by
  have haux : ∀ (fuel : Nat) (xs : List β),
      xs.length ≤ fuel → noThreeAdjTrue pred xs →
      countTrue pred xs ≤ 2 * countFalse pred xs + 2 := by
    intro fuel
    induction fuel with
    | zero =>
        intro xs hlen _
        have hnil : xs = [] := List.length_eq_zero_iff.mp (by omega)
        subst hnil; simp [countTrue, countFalse]
    | succ f' ih =>
        intro xs hlen hno
        cases xs with
        | nil => simp [countTrue, countFalse]
        | cons a t1 =>
        cases t1 with
        | nil => cases ha : pred a <;> simp [countTrue, countFalse, ha]
        | cons b t2 =>
        cases t2 with
        | nil => cases ha : pred a <;> cases hb : pred b <;> simp [countTrue, countFalse, ha, hb]
        | cons c rest =>
            rcases hno with ⟨habc, htail⟩
            cases ha : pred a with
            | false =>
                have h1 := ih (b :: c :: rest) (by simp at hlen ⊢; omega) htail
                simp [countTrue, countFalse, ha] at h1 ⊢ <;> omega
            | true =>
                cases hb : pred b with
                | false =>
                    have htail2 : noThreeAdjTrue pred (c :: rest) := by
                      cases rest with
                      | nil => trivial
                      | cons d r' =>
                          cases r' with
                          | nil => trivial
                          | cons _ _ => exact htail.2
                    have h1 := ih (c :: rest) (by simp at hlen ⊢; omega) htail2
                    simp [countTrue, countFalse, ha, hb] at h1 ⊢ <;> omega
                | true =>
                    have hc : pred c = false := habc ha hb
                    have htail3 : noThreeAdjTrue pred rest := by
                      cases rest with
                      | nil => trivial
                      | cons d r' =>
                          cases r' with
                          | nil => trivial
                          | cons e r'' =>
                              cases r'' with
                              | nil => trivial
                              | cons _ _ => exact htail.2.2
                    have h1 := ih rest (by simp at hlen ⊢; omega) htail3
                    simp [countTrue, countFalse, ha, hb, hc] at h1 ⊢ <;> omega
  exact haux l.length l (Nat.le_refl _) h

/-- **Sharp `Δ = 2` Compressed Length Bound (`|S_sing(q)| ≤ 4 E(q) + 2`, `|q| ≤ 6 E(q) + 2`)**. -/
theorem compressed_length_le_six_excess_add_two {α : Type} {q : List (Sym α)}
    (hcomp : HasNoThreeAdjSingletons q) :
    countTrue (isSingTok q) q ≤ 4 * excess q + 2 ∧ q.length ≤ 6 * excess q + 2 := by
  have hadj := noThreeAdjTrue_countTrue_le (isSingTok q) q hcomp
  have hns := (nonSing_count_and_sing_bound q).2
  have htot := countTrue_add_countFalse (isSingTok q) q
  omega

theorem compressed_target_length_le_six_excess_add_four {α : Type} {p q : List (Sym α)}
    (hcomp : HasNoThreeAdjSingletons q) (hlen : p.length = q.length + 2) :
    p.length ≤ 6 * excess q + 4 := by
  have hq := (compressed_length_le_six_excess_add_two hcomp).2
  omega

theorem split_of_not_hasNoThreeAdjSingletons {α : Type} {q : List (Sym α)}
    (hnot : ¬ HasNoThreeAdjSingletons q) :
    ∃ (q₁ q₂ : List (Sym α)) (za zb zc : Nat),
      q = q₁ ++ [Sym.var za, Sym.var zb, Sym.var zc] ++ q₂ ∧
      za ≠ zb ∧ za ≠ zc ∧ zb ≠ zc ∧
      za ∉ patVars q₁ ∧ za ∉ patVars q₂ ∧
      zb ∉ patVars q₁ ∧ zb ∉ patVars q₂ ∧
      zc ∉ patVars q₁ ∧ zc ∉ patVars q₂ := by
  have hfind : ∀ (pre rem : List (Sym α)),
      q = pre ++ rem → ¬ noThreeAdjTrue (isSingTok q) rem →
      ∃ q₁ q₂ s₁ s₂ s₃, q = q₁ ++ [s₁, s₂, s₃] ++ q₂ ∧
        isSingTok q s₁ = true ∧ isSingTok q s₂ = true ∧ isSingTok q s₃ = true := by
    intro pre rem
    induction rem generalizing pre with
    | nil => intro _ hn; exact absurd trivial hn
    | cons a t1 ih =>
        cases t1 with
        | nil => intro _ hn; exact absurd trivial hn
        | cons b t2 =>
            cases t2 with
            | nil => intro _ hn; exact absurd trivial hn
            | cons c rest =>
                intro hq_eq hn
                dsimp [noThreeAdjTrue] at hn
                by_cases habc :
                    isSingTok q a = true ∧ isSingTok q b = true ∧ isSingTok q c = true
                · exact ⟨pre, rest, a, b, c, by rw [hq_eq]; simp [List.append_assoc],
                    habc.1, habc.2.1, habc.2.2⟩
                · have himp : isSingTok q a = true → isSingTok q b = true →
                      isSingTok q c = false := by
                    intro ha hb
                    cases hc : isSingTok q c with
                    | false => rfl
                    | true => exact absurd ⟨ha, hb, hc⟩ habc
                  have hn_tail : ¬ noThreeAdjTrue (isSingTok q) (b :: c :: rest) :=
                    fun ht => hn ⟨himp, ht⟩
                  exact ih (pre ++ [a]) (by rw [hq_eq]; simp [List.append_assoc]) hn_tail
  rcases hfind [] q rfl hnot with ⟨q₁, q₂, s₁, s₂, s₃, hq_eq, hs1, hs2, hs3⟩
  cases s₁ with
  | const _ => simp [isSingTok] at hs1
  | var za =>
  cases s₂ with
  | const _ => simp [isSingTok] at hs2
  | var zb =>
  cases s₃ with
  | const _ => simp [isSingTok] at hs3
  | var zc =>
      simp only [isSingTok, decide_eq_true_eq] at hs1 hs2 hs3
      have hvc_app : ∀ (x : Nat) (l₁ l₂ : List (Sym α)),
          varCount x (l₁ ++ l₂) = varCount x l₁ + varCount x l₂ := by
        intro x l₁ l₂
        induction l₁ with
        | nil => simp [varCount]
        | cons s r ihr => cases s <;> simp [varCount, ihr] <;> omega
      have hva := hs1; rw [hq_eq, hvc_app, hvc_app] at hva
      simp only [varCount, ↓reduceIte] at hva
      have hvb := hs2; rw [hq_eq, hvc_app, hvc_app] at hvb
      simp only [varCount, ↓reduceIte] at hvb
      have hvc := hs3; rw [hq_eq, hvc_app, hvc_app] at hvc
      simp only [varCount, ↓reduceIte] at hvc
      have hab : za ≠ zb := by intro e; subst e; simp at hva; omega
      have hac : za ≠ zc := by intro e; subst e; simp at hva; omega
      have hbc : zb ≠ zc := by intro e; subst e; simp at hvb; omega
      have hza1 : za ∉ patVars q₁ := fun hm => by
        have hp := varCount_pos_of_mem_patVars hm; omega
      have hza2 : za ∉ patVars q₂ := fun hm => by
        have hp := varCount_pos_of_mem_patVars hm; omega
      have hzb1 : zb ∉ patVars q₁ := fun hm => by
        have hp := varCount_pos_of_mem_patVars hm; omega
      have hzb2 : zb ∉ patVars q₂ := fun hm => by
        have hp := varCount_pos_of_mem_patVars hm; omega
      have hzc1 : zc ∉ patVars q₁ := fun hm => by
        have hp := varCount_pos_of_mem_patVars hm; omega
      have hzc2 : zc ∉ patVars q₂ := fun hm => by
        have hp := varCount_pos_of_mem_patVars hm; omega
      exact ⟨q₁, q₂, za, zb, zc, hq_eq, hab, hac, hbc,
        hza1, hza2, hzb1, hzb2, hzc1, hzc2⟩

/-- **Theorem N11b (Full Iterative Binarization + 3-Singleton Compression Reduction at `Δ = 2`)**:
    Over **every** alphabet `α` (`a0 ≠ a1`), any `Δ = 2` pair `(p, q)` of **arbitrary length**
    satisfying `shortestSlice α p ⊆ twoStepSlice α q` compresses monotonically to a binary
    3-singleton-reduced pair `(p₀, q₀)` with `|q₀| ≤ 6 E(q₀) + 2` and `|p₀| ≤ 6 E(q₀) + 4`. -/
theorem exists_compressed_delta_two_reduction {α : Type} [DecidableEq α] {a0 a1 : α}
    (hne : a0 ≠ a1) {p q : List (Sym α)}
    (hlen : p.length = q.length + 2)
    (hsub : shortestSlice α p ⊆ twoStepSlice α q) :
    ∃ p₀ q₀ : List (Sym Bool),
      p₀.length = q₀.length + 2 ∧
      HasNoThreeAdjSingletons q₀ ∧
      excess q₀ = excess q ∧
      excess p₀ ≤ excess p ∧
      q₀.length ≤ 6 * excess q₀ + 2 ∧
      p₀.length ≤ 6 * excess q₀ + 4 ∧
      shortestSlice Bool p₀ ⊆ twoStepSlice Bool q₀ := by
  let pb := binarizePat a0 p
  let qb := binarizePat a0 q
  have hsub_b : shortestSlice Bool pb ⊆ twoStepSlice Bool qb :=
    shortestSlice_binarizePat_sub_twoStepSlice hne hlen hsub
  have hlen_b : pb.length = qb.length + 2 := by simp [pb, qb, hlen]
  have hcomp_loop : ∀ (M : Nat) (p₁ q₁ : List (Sym Bool)),
      q₁.length ≤ M →
      p₁.length = q₁.length + 2 →
      shortestSlice Bool p₁ ⊆ twoStepSlice Bool q₁ →
      ∃ p₀ q₀ : List (Sym Bool),
        p₀.length = q₀.length + 2 ∧
        HasNoThreeAdjSingletons q₀ ∧
        excess q₀ = excess q₁ ∧
        excess p₀ ≤ excess p₁ ∧
        shortestSlice Bool p₀ ⊆ twoStepSlice Bool q₀ := by
    intro M
    induction M with
    | zero =>
        intro p₁ q₁ hq0 hp1 hsub1
        have hnil : q₁ = [] := List.length_eq_zero_iff.mp (by omega)
        subst hnil
        exact ⟨p₁, [], hp1, trivial, rfl, Nat.le_refl _, hsub1⟩
    | succ M' ih =>
        intro p₁ q₁ hqM hp1 hsub1
        by_cases hcomp : HasNoThreeAdjSingletons q₁
        · exact ⟨p₁, q₁, hp1, hcomp, rfl, Nat.le_refl _, hsub1⟩
        · rcases split_of_not_hasNoThreeAdjSingletons hcomp with
            ⟨qL, qR, za, zb, zc, hq_split, hab, hac, hbc,
              hza1, hza2, hzb1, hzb2, hzc1, hzc2⟩
          let q' := qL ++ [Sym.var za, Sym.var zb] ++ qR
          let p' := deleteIdx (qL.length + 2) p₁
          have hsub' : shortestSlice Bool p' ⊆ twoStepSlice Bool q' :=
            (three_singleton_shortestSlice_sub_iff false hab hac hbc
              hza1 hza2 hzb1 hzb2 hzc1 hzc2 (hq_split ▸ hp1)).mp (hq_split ▸ hsub1)
          have hex_q' : excess q' = excess q₁ := by
            rw [hq_split]
            exact excess_three_singleton_compress hab hac hbc hza1 hza2 hzb1 hzb2 hzc1 hzc2
          have hk_lt : qL.length + 2 < p₁.length := by
            rw [hp1, hq_split]; simp <;> omega
          have hex_p' : excess p' ≤ excess p₁ := excess_deleteIdx_le _ _ hk_lt
          have hp'_len : p'.length = q'.length + 2 := by
            have hdl := deleteIdx_length (qL.length + 2) p₁ hk_lt
            dsimp [p', q'] at hdl ⊢
            rw [hp1, hq_split] at hdl
            simp at hdl ⊢; omega
          have hq'_le : q'.length ≤ M' := by
            have hlq : q₁.length = qL.length + 3 + qR.length := by rw [hq_split]; simp; omega
            dsimp [q']; simp; omega
          rcases ih p' q' hq'_le hp'_len hsub' with
            ⟨p₀, q₀, hp0_len, hcomp0, hex_q0, hex_p0, hsub0⟩
          exact ⟨p₀, q₀, hp0_len, hcomp0, hex_q0.trans hex_q',
            Nat.le_trans hex_p0 hex_p', hsub0⟩
  rcases hcomp_loop qb.length pb qb (Nat.le_refl _) hlen_b hsub_b with
    ⟨p₀, q₀, hp0_len, hcomp0, hex_q0, hex_p0, hsub0⟩
  have hqb_ex : excess qb = excess q := excess_binarizePat a0 q
  have hpb_ex : excess pb = excess p := excess_binarizePat a0 p
  refine ⟨p₀, q₀, hp0_len, hcomp0, hex_q0.trans hqb_ex, Nat.le_trans hex_p0 (le_of_eq hpb_ex),
    (compressed_length_le_six_excess_add_two hcomp0).2,
    compressed_target_length_le_six_excess_add_four hcomp0 hp0_len, hsub0⟩

end PatlangInclusionDepth
