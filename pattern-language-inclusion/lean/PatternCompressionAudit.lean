import PatlangInclusionDepth.DeltaOneAllExcess

namespace PatternCompressionAudit
open PatlangInclusionDepth
def twoStepSlice (α : Type) (q : List (Sym α)) : Set (List α) :=
  { w : List α | w ∈ patLang α q ∧ w.length = q.length + 2 }

def insertIdx {β : Type} : Nat → β → List β → List β
  | 0, d, l => d :: l
  | _ + 1, d, [] => [d]
  | k + 1, d, x :: xs => x :: insertIdx k d xs

theorem insertIdx_length {β : Type} :
    ∀ (k : Nat) (d : β) (l : List β), (insertIdx k d l).length = l.length + 1
  | 0, _, _ => by simp [insertIdx]
  | _ + 1, _, [] => by simp [insertIdx]
  | k + 1, d, _ :: xs => by simp [insertIdx, insertIdx_length k d xs]

theorem insertIdx_append_add {β : Type} :
    ∀ (u v : List β) (i : Nat) (d : β),
      insertIdx (u.length + i) d (u ++ v) = u ++ insertIdx i d v
  | [], _, _, _ => by simp
  | _ :: xs, v, i, d => by
      simp only [List.length_cons, Nat.succ_add, List.cons_append, insertIdx]
      rw [insertIdx_append_add xs v i d]

theorem insertIdx_append_of_le {β : Type} (d : β) :
    ∀ {u : List β} {i : Nat} (v : List β), i ≤ u.length →
      insertIdx i d (u ++ v) = insertIdx i d u ++ v
  | _, 0, _, _ => rfl
  | [], _ + 1, _, hi => by simp at hi
  | _ :: xs, k + 1, v, hi => by
      simp only [List.length_cons] at hi
      change _ :: insertIdx k d (xs ++ v) = _ :: (insertIdx k d xs ++ v)
      rw [insertIdx_append_of_le d v (show k ≤ xs.length by omega)]

theorem deleteIdx_append_of_lt {β : Type} :
    ∀ {u : List β} {i : Nat} (v : List β), i < u.length →
      deleteIdx i (u ++ v) = deleteIdx i u ++ v
  | [], _, _, hi => by simp at hi
  | _ :: _, 0, _, _ => rfl
  | _ :: xs, k + 1, v, hi => by
      simp only [List.length_cons] at hi
      change _ :: deleteIdx k (xs ++ v) = _ :: (deleteIdx k xs ++ v)
      rw [deleteIdx_append_of_lt v (show k < xs.length by omega)]

theorem deleteIdx_mid_block {β : Type} {u B v : List β} {idx : Nat}
    (hlo : u.length ≤ idx) (hhi : idx < u.length + B.length) :
    deleteIdx idx (u ++ B ++ v) = u ++ deleteIdx (idx - u.length) B ++ v := by
  have hidx : idx = u.length + (idx - u.length) := by omega
  have hassoc : u ++ B ++ v = u ++ (B ++ v) := by simp [List.append_assoc]
  rw [hassoc, hidx, deleteIdx_append_add, deleteIdx_append_of_lt v (by omega)]
  simp [List.append_assoc]

theorem insertIdx_mid_block {β : Type} (d : β) {u B' v : List β} {idx : Nat}
    (hlo : u.length ≤ idx) (hhi : idx ≤ u.length + B'.length) :
    insertIdx idx d (u ++ B' ++ v) = u ++ insertIdx (idx - u.length) d B' ++ v := by
  have hidx : idx = u.length + (idx - u.length) := by omega
  have hassoc : u ++ B' ++ v = u ++ (B' ++ v) := by simp [List.append_assoc]
  rw [hassoc, hidx, insertIdx_append_add, insertIdx_append_of_le d v (by omega)]
  simp [List.append_assoc]

private theorem split_len_ge_two {β : Type} {l : List β} (hl : 2 ≤ l.length) :
    ∃ b₀ : β, ∃ rest : List β, rest ≠ [] ∧ l = b₀ :: rest := by
  cases l with
  | nil => simp at hl
  | cons b₀ rest =>
      cases rest with
      | nil => simp at hl
      | cons b₁ r' => exact ⟨b₀, b₁ :: r', List.cons_ne_nil _ _, rfl⟩

private theorem split_len_ge_three {β : Type} {l : List β} (hl : 3 ≤ l.length) :
    ∃ b₀ b₁ : β, ∃ rest : List β, rest ≠ [] ∧ l = b₀ :: b₁ :: rest := by
  cases l with
  | nil => simp at hl
  | cons b₀ t₁ =>
      cases t₁ with
      | nil => simp at hl
      | cons b₁ rest =>
          cases rest with
          | nil => simp at hl
          | cons b₂ r' => exact ⟨b₀, b₁, b₂ :: r', List.cons_ne_nil _ _, rfl⟩

/-- **Theorem N11a (Exact 3-Singleton Bidirectional Cylinder Equivalence at `Δ = 2`)**:
    Over **every** alphabet `α`, whenever `q = q₁ ++ [Sym.var za, Sym.var zb, Sym.var zc] ++ q₂`
    has three adjacent pairwise-distinct singleton variables (`za, zb, zc ∉ patVars q₁ ∪ patVars q₂`),
    setting `q' := q₁ ++ [Sym.var za, Sym.var zb] ++ q₂` satisfies for every word `w : List α`
    of length `q.length + 2`:
    `w ∈ twoStepSlice α q ↔ deleteIdx (q₁.length + 2) w ∈ twoStepSlice α q'`. -/
theorem mem_twoStepSlice_three_singleton_iff {α : Type}
    {q₁ q₂ : List (Sym α)} {za zb zc : Nat}
    (hab : za ≠ zb) (hac : za ≠ zc) (hbc : zb ≠ zc)
    (hza1 : za ∉ patVars q₁) (hza2 : za ∉ patVars q₂)
    (hzb1 : zb ∉ patVars q₁) (hzb2 : zb ∉ patVars q₂)
    (hzc1 : zc ∉ patVars q₁) (hzc2 : zc ∉ patVars q₂)
    {w : List α}
    (hw_len : w.length = (q₁ ++ [Sym.var za, Sym.var zb, Sym.var zc] ++ q₂).length + 2) :
    w ∈ twoStepSlice α (q₁ ++ [Sym.var za, Sym.var zb, Sym.var zc] ++ q₂) ↔
      deleteIdx (q₁.length + 2) w ∈ twoStepSlice α (q₁ ++ [Sym.var za, Sym.var zb] ++ q₂) := by
  have hq_len : (q₁ ++ [Sym.var za, Sym.var zb, Sym.var zc] ++ q₂).length =
      q₁.length + 3 + q₂.length := by simp; omega
  have hq'_len : (q₁ ++ [Sym.var za, Sym.var zb] ++ q₂).length =
      q₁.length + 2 + q₂.length := by simp; omega
  have hk_lt : q₁.length + 2 < w.length := by omega
  have hdel_len : (deleteIdx (q₁.length + 2) w).length =
      (q₁ ++ [Sym.var za, Sym.var zb] ++ q₂).length + 2 := by
    have hdl := deleteIdx_length (q₁.length + 2) w hk_lt
    omega
  constructor
  · rintro ⟨⟨h, rfl⟩, _⟩
    refine ⟨?_, hdel_len⟩
    let B := h.toFun za ++ h.toFun zb ++ h.toFun zc
    have heval : evalPat h (q₁ ++ [Sym.var za, Sym.var zb, Sym.var zc] ++ q₂) =
        evalPat h q₁ ++ B ++ evalPat h q₂ := by
      dsimp [B]; simp [evalPat_append, evalPat, evalSym, List.append_assoc]
    have hge1 := evalPat_length_ge h q₁
    have hge2 := evalPat_length_ge h q₂
    have hga : 1 ≤ (h.toFun za).length := List.length_pos_iff.mpr (h.nonempty za)
    have hgb : 1 ≤ (h.toFun zb).length := List.length_pos_iff.mpr (h.nonempty zb)
    have hgc : 1 ≤ (h.toFun zc).length := List.length_pos_iff.mpr (h.nonempty zc)
    have hB_ge3 : 3 ≤ B.length := by dsimp [B]; simp; omega
    have htot : (evalPat h q₁).length + B.length + (evalPat h q₂).length =
        q₁.length + 5 + q₂.length := by
      have hl := hw_len; rw [heval, hq_len] at hl
      simp only [List.length_append] at hl; omega
    have hlo : (evalPat h q₁).length ≤ q₁.length + 2 := by omega
    have hhi : q₁.length + 2 < (evalPat h q₁).length + B.length := by omega
    let B' := deleteIdx ((q₁.length + 2) - (evalPat h q₁).length) B
    have hB'_ge2 : 2 ≤ B'.length := by
      have hdl := deleteIdx_length ((q₁.length + 2) - (evalPat h q₁).length) B (by omega)
      dsimp [B']; omega
    rcases split_len_ge_two hB'_ge2 with ⟨b₀, brest, hbrest_ne, hB'_eq⟩
    let h' : GroundSubst α :=
      { toFun := fun u => if u = za then [b₀] else if u = zb then brest else h.toFun u
        nonempty := fun u => by split_ifs <;> first | exact List.cons_ne_nil _ _ | exact hbrest_ne | exact h.nonempty u }
    refine ⟨h', ?_⟩
    have hc1 : evalPat h' q₁ = evalPat h q₁ :=
      evalPat_congr_on_vars (fun u hu => by
        have u1 : u ≠ za := fun e => hza1 (e ▸ hu)
        have u2 : u ≠ zb := fun e => hzb1 (e ▸ hu)
        simp [h', u1, u2])
    have hc2 : evalPat h' q₂ = evalPat h q₂ :=
      evalPat_congr_on_vars (fun u hu => by
        have u1 : u ≠ za := fun e => hza2 (e ▸ hu)
        have u2 : u ≠ zb := fun e => hzb2 (e ▸ hu)
        simp [h', u1, u2])
    have hba : zb ≠ za := Ne.symm hab
    rw [heval, deleteIdx_mid_block hlo hhi]
    change evalPat h' (q₁ ++ [Sym.var za, Sym.var zb] ++ q₂) =
      evalPat h q₁ ++ B' ++ evalPat h q₂
    rw [hB'_eq]
    simp [evalPat_append, evalPat, evalSym, hc1, hc2, h', hba, List.append_assoc]
  · rintro ⟨⟨h', hh'⟩, _⟩
    refine ⟨?_, hw_len⟩
    rcases split_at_index (q₁.length + 2) w hk_lt with ⟨wL, d, wR, hwL_len, hw_eq, hdel_eq⟩
    have hw_ins : insertIdx (q₁.length + 2) d (deleteIdx (q₁.length + 2) w) = w := by
      rw [hdel_eq, show q₁.length + 2 = wL.length + 0 by omega, insertIdx_append_add]
      simp [insertIdx, hw_eq, List.append_assoc]
    let B' := h'.toFun za ++ h'.toFun zb
    have heval' : evalPat h' (q₁ ++ [Sym.var za, Sym.var zb] ++ q₂) =
        evalPat h' q₁ ++ B' ++ evalPat h' q₂ := by
      dsimp [B']; simp [evalPat_append, evalPat, evalSym, List.append_assoc]
    rw [heval'] at hh'
    have hge1 := evalPat_length_ge h' q₁
    have hge2 := evalPat_length_ge h' q₂
    have hga : 1 ≤ (h'.toFun za).length := List.length_pos_iff.mpr (h'.nonempty za)
    have hgb : 1 ≤ (h'.toFun zb).length := List.length_pos_iff.mpr (h'.nonempty zb)
    have hB'_ge2 : 2 ≤ B'.length := by dsimp [B']; simp; omega
    have htot' : (evalPat h' q₁).length + B'.length + (evalPat h' q₂).length =
        q₁.length + 4 + q₂.length := by
      have hl := congrArg List.length hh'
      rw [hdel_len, hq'_len] at hl
      simp only [List.length_append] at hl; omega
    have hlo : (evalPat h' q₁).length ≤ q₁.length + 2 := by omega
    have hhi : q₁.length + 2 ≤ (evalPat h' q₁).length + B'.length := by omega
    let B := insertIdx ((q₁.length + 2) - (evalPat h' q₁).length) d B'
    have hB_ge3 : 3 ≤ B.length := by
      dsimp [B]; rw [insertIdx_length]; omega
    rcases split_len_ge_three hB_ge3 with ⟨b₀, b₁, brest, hbrest_ne, hB_eq⟩
    let h : GroundSubst α :=
      { toFun := fun u =>
          if u = za then [b₀]
          else if u = zb then [b₁]
          else if u = zc then brest
          else h'.toFun u
        nonempty := fun u => by
          split_ifs
          · simp
          · simp
          · exact hbrest_ne
          · exact h'.nonempty u }
    refine ⟨h, ?_⟩
    have hc1 : evalPat h q₁ = evalPat h' q₁ :=
      evalPat_congr_on_vars (fun u hu => by
        have u1 : u ≠ za := fun e => hza1 (e ▸ hu)
        have u2 : u ≠ zb := fun e => hzb1 (e ▸ hu)
        have u3 : u ≠ zc := fun e => hzc1 (e ▸ hu)
        simp [h, u1, u2, u3])
    have hc2 : evalPat h q₂ = evalPat h' q₂ :=
      evalPat_congr_on_vars (fun u hu => by
        have u1 : u ≠ za := fun e => hza2 (e ▸ hu)
        have u2 : u ≠ zb := fun e => hzb2 (e ▸ hu)
        have u3 : u ≠ zc := fun e => hzc2 (e ▸ hu)
        simp [h, u1, u2, u3])
    have hba : zb ≠ za := Ne.symm hab
    have hca : zc ≠ za := Ne.symm hac
    have hcb : zc ≠ zb := Ne.symm hbc
    have hins_eq : w = evalPat h' q₁ ++ B ++ evalPat h' q₂ := by
      rw [← hw_ins, ← hh', insertIdx_mid_block d hlo hhi]
    rw [hins_eq]
    change evalPat h (q₁ ++ [Sym.var za, Sym.var zb, Sym.var zc] ++ q₂) =
      evalPat h' q₁ ++ B ++ evalPat h' q₂
    rw [hB_eq]
    simp [evalPat_append, evalPat, evalSym, hc1, hc2, h, hba, hca, hcb, List.append_assoc]

theorem excess_three_singleton_compress {α : Type} {q₁ q₂ : List (Sym α)} {za zb zc : Nat}
    (hab : za ≠ zb) (hac : za ≠ zc) (hbc : zb ≠ zc)
    (hza1 : za ∉ patVars q₁) (hza2 : za ∉ patVars q₂)
    (hzb1 : zb ∉ patVars q₁) (hzb2 : zb ∉ patVars q₂)
    (hzc1 : zc ∉ patVars q₁) (hzc2 : zc ∉ patVars q₂) :
    excess (q₁ ++ [Sym.var za, Sym.var zb] ++ q₂) =
      excess (q₁ ++ [Sym.var za, Sym.var zb, Sym.var zc] ++ q₂) := by
  have heq : q₁ ++ [Sym.var za, Sym.var zb, Sym.var zc] ++ q₂ =
      (q₁ ++ [Sym.var za]) ++ [Sym.var zb, Sym.var zc] ++ q₂ := by
    simp [List.append_assoc]
  have heq' : q₁ ++ [Sym.var za, Sym.var zb] ++ q₂ =
      (q₁ ++ [Sym.var za]) ++ [Sym.var zb] ++ q₂ := by
    simp [List.append_assoc]
  rw [heq, heq']
  refine excess_adj_singleton_compress hbc ?_ hzb2 ?_ hzc2
  · simp [patVars_append, patVars, hzb1, Ne.symm hab]
  · simp [patVars_append, patVars, hzc1, Ne.symm hac]


private theorem card_image_leftInv₂ {α β : Type} [DecidableEq α] [DecidableEq β]
    (S : Finset α) (g : α → β) (inv : β → α)
    (hinv : ∀ x ∈ S, inv (g x) = x) :
    (S.image g).card = S.card := by
  induction S using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
      have hinv_s : ∀ x ∈ s, inv (g x) = x :=
        fun x hx => hinv x (Finset.mem_insert_of_mem hx)
      have hnot : g a ∉ s.image g := by
        rw [Finset.mem_image]
        rintro ⟨x, hx, hgx⟩
        have h1 : inv (g x) = x := hinv_s x hx
        have h2 : inv (g a) = a := hinv a (Finset.mem_insert_self a s)
        rw [hgx, h2] at h1
        exact ha (h1 ▸ hx)
      rw [Finset.image_insert, Finset.card_insert_of_notMem hnot,
          Finset.card_insert_of_notMem ha, ih hinv_s]

private theorem deleteIdx_zipXor3 :
    ∀ (k : Nat) (x y z : List Bool),
      x.length = y.length → y.length = z.length →
      deleteIdx k (zipXor3 x y z) = zipXor3 (deleteIdx k x) (deleteIdx k y) (deleteIdx k z)
  | 0, [], [], [], _, _ => rfl
  | 0, _ :: _, _ :: _, _ :: _, _, _ => rfl
  | 0, [], _ :: _, _, hxy, _ => by simp at hxy
  | 0, _ :: _, [], _, hxy, _ => by simp at hxy
  | 0, _ :: _, _ :: _, [], _, hyz => by simp at hyz
  | _ + 1, [], [], [], _, _ => rfl
  | k + 1, _ :: xs, _ :: ys, _ :: zs, hxy, hyz => by
      simp only [List.length_cons] at hxy hyz
      simp [zipXor3, deleteIdx, deleteIdx_zipXor3 k xs ys zs (by omega) (by omega)]
  | _ + 1, [], _ :: _, _, hxy, _ => by simp at hxy
  | _ + 1, _ :: _, [], _, hxy, _ => by simp at hxy
  | _ + 1, _ :: _, _ :: _, [], _, hyz => by simp at hyz

private theorem insertIdx_deleteIdx_of_getBit :
    ∀ (k : Nat) (w : List Bool) (c : Bool),
      k < w.length → getBit k w = c → insertIdx k c (deleteIdx k w) = w
  | _, [], _, hk, _ => by simp at hk
  | 0, _ :: _, _, _, hc => by simp only [getBit] at hc; subst hc; rfl
  | k + 1, b :: bs, c, hk, hc => by
      simp only [List.length_cons] at hk
      simp only [getBit] at hc
      simp [deleteIdx, insertIdx, insertIdx_deleteIdx_of_getBit k bs c (by omega) hc]

private theorem insertIdx_zipXor3 :
    ∀ (k : Nat) (x y z : List Bool) (a b c : Bool),
      x.length = y.length → y.length = z.length →
      insertIdx k (xor3 a b c) (zipXor3 x y z) =
        zipXor3 (insertIdx k a x) (insertIdx k b y) (insertIdx k c z)
  | 0, _, _, _, _, _, _, _, _ => rfl
  | _ + 1, [], [], [], _, _, _, _, _ => rfl
  | k + 1, _ :: xs, _ :: ys, _ :: zs, a, b, c, hxy, hyz => by
      simp only [List.length_cons] at hxy hyz
      simp [zipXor3, insertIdx, insertIdx_zipXor3 k xs ys zs a b c (by omega) (by omega)]
  | _ + 1, [], _ :: _, _, _, _, _, hxy, _ => by simp at hxy
  | _ + 1, _ :: _, [], _, _, _, _, hxy, _ => by simp at hxy
  | _ + 1, _ :: _, _ :: _, [], _, _, _, _, hyz => by simp at hyz

private theorem getBit_insertIdx_self :
    ∀ (k : Nat) (c : Bool) (u : List Bool),
      k ≤ u.length → getBit k (insertIdx k c u) = c
  | 0, _, _, _ => rfl
  | _ + 1, _, [], hk => by simp at hk
  | k + 1, c, _ :: us, hk => by
      simp only [List.length_cons] at hk
      simpa [insertIdx, getBit] using getBit_insertIdx_self k c us (by omega)

private theorem deleteIdx_insertIdx_self :
    ∀ (k : Nat) (c : Bool) (u : List Bool),
      k ≤ u.length → deleteIdx k (insertIdx k c u) = u
  | 0, _, _, _ => rfl
  | _ + 1, _, [], hk => by simp at hk
  | k + 1, c, _ :: us, hk => by
      simp only [List.length_cons] at hk
      simp [insertIdx, deleteIdx, deleteIdx_insertIdx_self k c us (by omega)]

/-- **Closure Rule 5 (Exact Bidirectional `↔` Preservation of `Δ = 2` Affine Boundedness Under
    3-Singleton Compression)**. -/
theorem twoStepSlice_hasAffineBound_three_singleton_iff
    {q₁ q₂ : List (Sym Bool)} {za zb zc : Nat}
    (hab : za ≠ zb) (hac : za ≠ zc) (hbc : zb ≠ zc)
    (hza1 : za ∉ patVars q₁) (hza2 : za ∉ patVars q₂)
    (hzb1 : zb ∉ patVars q₁) (hzb2 : zb ∉ patVars q₂)
    (hzc1 : zc ∉ patVars q₁) (hzc2 : zc ∉ patVars q₂) :
    HasAffineBound ((q₁ ++ [Sym.var za, Sym.var zb, Sym.var zc] ++ q₂).length + 2)
        (twoStepSlice Bool (q₁ ++ [Sym.var za, Sym.var zb, Sym.var zc] ++ q₂))
        ((patVars (q₁ ++ [Sym.var za, Sym.var zb, Sym.var zc] ++ q₂)).card + 3) ↔
      HasAffineBound ((q₁ ++ [Sym.var za, Sym.var zb] ++ q₂).length + 2)
        (twoStepSlice Bool (q₁ ++ [Sym.var za, Sym.var zb] ++ q₂))
        ((patVars (q₁ ++ [Sym.var za, Sym.var zb] ++ q₂)).card + 3) := by
  let q := q₁ ++ [Sym.var za, Sym.var zb, Sym.var zc] ++ q₂
  let q' := q₁ ++ [Sym.var za, Sym.var zb] ++ q₂
  let idx := q₁.length + 2
  have hlen_rel : q.length + 2 = (q'.length + 2) + 1 := by dsimp [q, q']; simp <;> omega
  have hidx_le : idx ≤ q'.length + 2 := by dsimp [idx, q']; simp <;> omega
  have hidx_lt : idx < q.length + 2 := by omega
  have hpv_rel : (patVars q).card = (patVars q').card + 1 := by
    have hex_eq := excess_three_singleton_compress hab hac hbc hza1 hza2 hzb1 hzb2 hzc1 hzc2
    change excess q' = excess q at hex_eq
    have c1 := patVars_card_le_length q
    have c2 := patVars_card_le_length q'
    have hql : q.length = q'.length + 1 := by dsimp [q, q']; simp <;> omega
    unfold excess at hex_eq
    omega
  constructor
  · intro hbq
    refine ⟨fun _ hw => hw.2, fun A' hA' hxor' => ?_⟩
    let A₀ := A'.image (insertIdx idx false)
    let A₁ := A'.image (insertIdx idx true)
    let A := A₀ ∪ A₁
    have hdisj : Disjoint A₀ A₁ := by
      rw [Finset.disjoint_left]
      intro w hw0 hw1
      rcases Finset.mem_image.mp hw0 with ⟨u₀, hu₀, rfl⟩
      rcases Finset.mem_image.mp hw1 with ⟨u₁, hu₁, heq10⟩
      have hl0 : idx ≤ u₀.length := by have l := (hA' u₀ hu₀).2; change u₀.length = q'.length + 2 at l; omega
      have hl1 : idx ≤ u₁.length := by have l := (hA' u₁ hu₁).2; change u₁.length = q'.length + 2 at l; omega
      have hb0 := getBit_insertIdx_self idx false u₀ hl0
      have hb1 := getBit_insertIdx_self idx true u₁ hl1
      rw [heq10] at hb1
      rw [hb0] at hb1
      simp at hb1
    have hcard0 : A₀.card = A'.card :=
      card_image_leftInv₂ A' (insertIdx idx false) (deleteIdx idx)
        (fun u hu => deleteIdx_insertIdx_self idx false u (by have l := (hA' u hu).2; change u.length = q'.length + 2 at l; omega))
    have hcard1 : A₁.card = A'.card :=
      card_image_leftInv₂ A' (insertIdx idx true) (deleteIdx idx)
        (fun u hu => deleteIdx_insertIdx_self idx true u (by have l := (hA' u hu).2; change u.length = q'.length + 2 at l; omega))
    have hA_card : A.card = 2 * A'.card := by
      dsimp [A]; rw [Finset.card_union_of_disjoint hdisj, hcard0, hcard1]; omega
    have hbase : ∀ w ∈ A, ∃ u ∈ A', ∃ b : Bool, w = insertIdx idx b u := by
      intro w hw
      rcases Finset.mem_union.mp hw with hw0 | hw1
      · rcases Finset.mem_image.mp hw0 with ⟨u, hu, rfl⟩
        exact ⟨u, hu, false, rfl⟩
      · rcases Finset.mem_image.mp hw1 with ⟨u, hu, rfl⟩
        exact ⟨u, hu, true, rfl⟩
    have hA_sub : ∀ w ∈ A, w ∈ twoStepSlice Bool q := by
      intro w hw
      rcases hbase w hw with ⟨u, hu, b, rfl⟩
      have hul : u.length = q'.length + 2 := (hA' u hu).2
      have hwl : (insertIdx idx b u).length = q.length + 2 := by
        rw [insertIdx_length, hul]; omega
      have hdel_u : deleteIdx idx (insertIdx idx b u) = u :=
        deleteIdx_insertIdx_self idx b u (by omega)
      refine (mem_twoStepSlice_three_singleton_iff hab hac hbc
        hza1 hza2 hzb1 hzb2 hzc1 hzc2 hwl).mpr ?_
      rw [hdel_u]
      exact hA' u hu
    have hA_xor : IsXor3Closed A := by
      intro x hx y hy z hz
      rcases hbase x hx with ⟨ux, hux, bx, rfl⟩
      rcases hbase y hy with ⟨uy, huy, by_, rfl⟩
      rcases hbase z hz with ⟨uz, huz, bz, rfl⟩
      have lx := (hA' ux hux).2
      have ly := (hA' uy huy).2
      have lz := (hA' uz huz).2
      rw [← insertIdx_zipXor3 idx ux uy uz bx by_ bz (lx.trans ly.symm) (ly.trans lz.symm)]
      have hmem_u : zipXor3 ux uy uz ∈ A' := hxor' ux hux uy huy uz huz
      cases hbx : xor3 bx by_ bz
      · exact Finset.mem_union_left _ (Finset.mem_image.mpr ⟨_, hmem_u, by first | rfl | rw [hbx]⟩)
      · exact Finset.mem_union_right _ (Finset.mem_image.mpr ⟨_, hmem_u, by first | rfl | rw [hbx]⟩)
    have hub := hbq.2 A hA_sub hA_xor
    rw [hpv_rel, show (patVars q').card + 1 + 3 = ((patVars q').card + 3) + 1 by omega,
        Nat.pow_succ] at hub
    change A'.card ≤ 2 ^ ((patVars q').card + 3)
    omega
  · intro hbq'
    have hW_len : ∀ w ∈ twoStepSlice Bool q, w.length = q.length + 2 := fun _ hw => hw.2
    have hhalf : ∀ c : Bool,
        HasAffineBound (q.length + 2)
          {w : List Bool | w ∈ twoStepSlice Bool q ∧ getBit idx w = c}
          ((patVars q').card + 3) := by
      intro c
      refine ⟨fun w hw => hw.1.2, fun A hA hxor => ?_⟩
      let A' := A.image (deleteIdx idx)
      have hinv : ∀ w ∈ A, insertIdx idx c (deleteIdx idx w) = w := by
        intro w hw
        have hwl := (hA w hw).1.2
        exact insertIdx_deleteIdx_of_getBit idx w c (by omega) (hA w hw).2
      have hcard_eq : A'.card = A.card := card_image_leftInv₂ A (deleteIdx idx) (insertIdx idx c) hinv
      have hA'_sub : ∀ u ∈ A', u ∈ twoStepSlice Bool q' := by
        intro u hu
        rcases Finset.mem_image.mp hu with ⟨w, hw, rfl⟩
        exact (mem_twoStepSlice_three_singleton_iff hab hac hbc
          hza1 hza2 hzb1 hzb2 hzc1 hzc2 (hA w hw).1.2).mp (hA w hw).1
      have hA'_xor : IsXor3Closed A' := by
        intro x' hx' y' hy' z' hz'
        rcases Finset.mem_image.mp hx' with ⟨x, hx, rfl⟩
        rcases Finset.mem_image.mp hy' with ⟨y, hy, rfl⟩
        rcases Finset.mem_image.mp hz' with ⟨z, hz, rfl⟩
        have lx := (hA x hx).1.2
        have ly := (hA y hy).1.2
        have lz := (hA z hz).1.2
        rw [← deleteIdx_zipXor3 idx x y z (lx.trans ly.symm) (ly.trans lz.symm)]
        exact Finset.mem_image.mpr ⟨zipXor3 x y z, hxor x hx y hy z hz, rfl⟩
      rw [← hcard_eq]
      exact hbq'.2 A' hA'_sub hA'_xor
    have hres := hasAffineBound_of_bit_slice hW_len hidx_lt false
      (hhalf false)
      (hasAffineBound_mono_exp (by omega) (hhalf true))
    have hexp_eq : ((patVars q').card + 3) + 1 = (patVars q).card + 3 := by omega
    rwa [hexp_eq] at hres

end PatternCompressionAudit
