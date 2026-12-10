import PatternOriginalDeltaTwoReduction
namespace PatlangInclusionDepth
theorem bool_delta_two_excess_le_add_one_of_affineBound {p q : List (Sym Bool)}
    (hlen : p.length = q.length + 2)
    (hsub : shortestSlice Bool p ⊆ twoStepSlice Bool q)
    (haff : HasAffineBound (q.length + 2) (twoStepSlice Bool q) ((patVars q).card + 3)) :
    excess q ≤ excess p + 1 := by
  have hfin_sub : ∀ w ∈ shortestWordsFinset p, w ∈ twoStepSlice Bool q :=
    fun w hw => hsub ((mem_shortestWordsFinset_iff p w).mp hw)
  have hcard_le : (shortestWordsFinset p).card ≤ 2 ^ ((patVars q).card + 3) :=
    haff.2 (shortestWordsFinset p) hfin_sub (shortestWordsFinset_isXor3Closed p)
  rw [shortestWordsFinset_card] at hcard_le
  have hpv_le : (patVars p).card ≤ (patVars q).card + 3 := (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp hcard_le
  have c1 := patVars_card_le_length p
  have c2 := patVars_card_le_length q
  unfold excess
  omega

/-- **Theorem N13a (All-Alphabet `Δ = 2` Strict Monotonicity Under Sharp Binary Affine Bound)**:
    Over **every** alphabet `α` (`a0 ≠ a1`), if `|p| = |q| + 2`, `patLang α p ⊂ patLang α q`,
    and `HasAffineBound (|q| + 2) (twoStepSlice Bool (binarizePat a0 q)) (#var(q) + 3)`,
    then `luoMeasure q < luoMeasure p`. -/
theorem all_alphabet_delta_two_strict_monotonicity_of_affineBound {α : Type} [DecidableEq α]
    {a0 a1 : α} (hne : a0 ≠ a1) {p q : List (Sym α)}
    (hlen : p.length = q.length + 2)
    (haff : HasAffineBound ((binarizePat a0 q).length + 2)
      (twoStepSlice Bool (binarizePat a0 q))
      ((patVars (binarizePat a0 q)).card + 3))
    (hstrict : patLang α p ⊂ patLang α q) :
    luoMeasure q < luoMeasure p := by
  have hslice_α : shortestSlice α p ⊆ twoStepSlice α q :=
    shortestSlice_sub_twoStepSlice_of_patLang_sub hlen hstrict.1
  have hslice_b : shortestSlice Bool (binarizePat a0 p) ⊆
      twoStepSlice Bool (binarizePat a0 q) :=
    shortestSlice_binarizePat_sub_twoStepSlice hne hlen hslice_α
  have hlen_b : (binarizePat a0 p).length = (binarizePat a0 q).length + 2 := by simp [hlen]
  have hex_le := bool_delta_two_excess_le_add_one_of_affineBound hlen_b hslice_b haff
  simp only [excess_binarizePat] at hex_le
  rw [luoMeasure_eq_length_add_excess q, luoMeasure_eq_length_add_excess p]
  omega

/-- **Theorem N13b (Exact All-`Δ`, All-Length, All-Alphabet Dichotomy for `E(q) ≤ 3`)**:
    Across **all** alphabets `α` (`a0 ≠ a1`), **all** non-empty patterns `p`, **all** length
    differences `Δ = |p| - |q| ≥ 0`, and **all** superset patterns `q` with `excess q ≤ 3`:
    if `patLang α p ⊂ patLang α q`, then EITHER `luoMeasure q < luoMeasure p` holds, OR
    `p.length = q.length + 2`, `excess q = 3`, `excess p = 1`, AND there exists a
    3-singleton-reduced binary pair `(p₀, q₀)` with `q₀.length ≤ 20`, `p₀.length = q₀.length + 2 ≤ 22`,
    `excess q₀ = 3`, `excess p₀ ≤ 1`, `shortestSlice Bool p₀ ⊆ twoStepSlice Bool q₀`, and
    `¬ HasAffineBound (q₀.length + 2) (twoStepSlice Bool q₀) ((patVars q₀).card + 3)`. -/
theorem excess_le_three_all_delta_dichotomy {α : Type} [DecidableEq α] {a0 a1 : α}
    (hne : a0 ≠ a1) {p q : List (Sym α)}
    (hp : p ≠ []) (hex_q : excess q ≤ 3)
    (hstrict : patLang α p ⊂ patLang α q) :
    luoMeasure q < luoMeasure p ∨
    (p.length = q.length + 2 ∧
     excess q = 3 ∧
     excess p = 1 ∧
     ∃ p₀ q₀ : List (Sym Bool),
       p₀.length = q₀.length + 2 ∧
       HasNoThreeAdjSingletons q₀ ∧
       q₀.length ≤ 20 ∧
       p₀.length ≤ 22 ∧
       excess q₀ = 3 ∧
       excess p₀ ≤ 1 ∧
       shortestSlice Bool p₀ ⊆ twoStepSlice Bool q₀ ∧
       ¬ HasAffineBound (q₀.length + 2) (twoStepSlice Bool q₀) ((patVars q₀).card + 3)) := by
  by_cases hex_q2 : excess q ≤ 2
  · exact Or.inl (excess_le_two_all_delta_strict_monotonicity hne hp hex_q2 hstrict)
  · have hex_q3 : excess q = 3 := by omega
    by_cases hdelta1 : p.length ≤ q.length + 1
    · exact Or.inl (delta_le_one_all_excess_strict_monotonicity hne hdelta1 hstrict)
    · by_cases hex_p0 : excess p = 0
      · exact Or.inl (cofinite_all_excess_strict_monotonicity hne hp hex_p0 hstrict)
      · by_cases hdelta3 : q.length + 3 ≤ p.length
        · left
          rw [luoMeasure_eq_length_add_excess q, luoMeasure_eq_length_add_excess p]
          omega
        · have hlen2 : p.length = q.length + 2 := by omega
          by_cases hex_p2 : 2 ≤ excess p
          · left
            rw [luoMeasure_eq_length_add_excess q, luoMeasure_eq_length_add_excess p]
            omega
          · have hex_p1 : excess p = 1 := by omega
            have hslice : shortestSlice α p ⊆ twoStepSlice α q :=
              shortestSlice_sub_twoStepSlice_of_patLang_sub hlen2 hstrict.1
            rcases exists_compressed_delta_two_reduction hne hlen2 hslice with
              ⟨p₀, q₀, hp0_len, hcomp0, hex_q0, hex_p0, hq0_ub, hp0_ub, hsub0⟩
            by_cases haff0 :
                HasAffineBound (q₀.length + 2) (twoStepSlice Bool q₀) ((patVars q₀).card + 3)
            · have hex0_le := bool_delta_two_excess_le_add_one_of_affineBound hp0_len hsub0 haff0
              omega
            · right
              refine ⟨hlen2, hex_q3, hex_p1, p₀, q₀, hp0_len, hcomp0, ?_, ?_, ?_, ?_, hsub0, haff0⟩
              · omega
              · omega
              · omega
              · omega

end PatlangInclusionDepth
