import PatternE3AffineReceipt
import PatternSingleOccurrenceOrder
namespace E3LiteralSubsequence
open PatlangInclusionDepth N12WordAffine LiteralProjectionBoundary SingleOccurrenceOrder
def superwords (s:List Bool)(n:Nat):Set (List Bool):={w|w.length=n ∧ s.Sublist w}
private theorem all_words (n:Nat):HasAffineBound n (superwords [] n) n:=by
  classical
  refine ⟨fun w hw=>hw.1,?_⟩
  intro A incl clo
  by_cases hn:A.Nonempty
  · let len:∀w∈A,w.length=n:=fun w m=>(incl w m).1
    rw [exact_flat_card n A len clo hn,Nat.pow_le_pow_iff_right (by decide:1<(2:Nat))]
    simpa using (Submodule.finrank_le (wordFlat n A len clo).direction)
  · simp [Finset.not_nonempty_iff_eq_empty.mp hn]
private theorem frozen (s:List Bool)(n:Nat)(hs:n≤s.length):
    HasAffineBound n (superwords s n) (n-s.length):=by
  classical
  refine ⟨fun w hw=>hw.1,?_⟩
  intro A incl _
  have only:∀w∈A,s=w:=by
    intro w hw;obtain ⟨len,sub⟩:=incl w hw
    exact sub.eq_of_length_le (len ▸ hs)
  have card:A.card≤1:=Finset.card_le_one.mpr (fun u hu v hv=>(only u hu).symm.trans (only v hv))
  simpa [Nat.sub_eq_zero_of_le hs] using card
/-- For every fixed binary ordered subsequence s, any genuine length-n XOR3-flat all of whose
words contain s has codimension at least |s| (for |s|≤n). No commutativity/reordering of literals. -/
theorem subsequence_bound (n:Nat)(s:List Bool):HasAffineBound n (superwords s n) (n-s.length):=by
  induction n generalizing s with
  | zero=>exact frozen s 0 (by omega)
  | succ m ih=>
    cases s with
    | nil=>simpa using all_words (m+1)
    | cons b t=>
      by_cases sat:m+1≤(b::t).length
      · exact frozen _ _ sat
      · have small:t.length<m:=by simp at sat;omega
        have e:(m+1)-(b::t).length=(m-(b::t).length)+1:=by simp;omega
        rw [e]
        apply hasAffineBound_of_bit_slice (idx:=0) (fun w h=>h.1) (by omega) (!b)
        · apply hasAffineBound_of_cons_sub (!b) (W':=superwords (b::t) m) _ (ih _)
          rintro w ⟨⟨len,sub⟩,bit⟩
          refine ⟨len,bit,?_⟩
          cases w with
          | nil=>simp at len
          | cons x xs=>
            change x= !b at bit
            subst x; refine ⟨by simpa using len,?_⟩
            have d:(!b)≠b:=by cases b <;> decide
            simpa [SingleOccurrenceOrder.residual,d] using (one_prefix (b::t) xs (!b)).mp sub
        · rw [Bool.not_not]
          have eq:m-(b::t).length+1=m-t.length:=by simp;omega
          rw [eq]
          apply hasAffineBound_of_cons_sub b (W':=superwords t m) _ (ih _)
          rintro w ⟨⟨len,sub⟩,bit⟩
          refine ⟨len,bit,?_⟩
          cases w with
          | nil=>simp at len
          | cons x xs=>
            change x=b at bit;subst x;exact ⟨by simpa using len,List.cons_sublist_cons.mp sub⟩
/-- This applies to the original nonerasing language for *any* pattern and any output length,
not just the 70,632-case table or either two-step or three-excess data. -/
theorem original_at_every_length (q:List (Sym Bool))(n:Nat):
    HasAffineBound n {w:List Bool|w∈patLang Bool q ∧ w.length=n} (n-(literals q).length):=by
  apply hasAffineBound_mono_set _ (subsequence_bound n (literals q))
  rintro w ⟨⟨h,rfl⟩,len⟩;exact ⟨len,literal_subword h q⟩
/-- An unconditional infinite subclass of the strong excess-three conjecture, now with no
endpoint assumptions, no restriction on name/gap distribution, and no finite certificate. -/
theorem e3_any_two_literals (q:List (Sym Bool))(he:excess q=3)(two:2≤(literals q).length):
    E3AllLengths.bound q:=by
  apply hasAffineBound_mono_exp _ (original_at_every_length q (q.length+2))
  have le:=patVars_card_le_length q
  unfold excess at he;omega
private theorem prefix_xor (s a b c:List Bool):
    zipXor3 (s++a) (s++b) (s++c)=s++zipXor3 a b c:=by
  induction s with | nil=>rfl | cons h s ih=>simp [zipXor3,xor3_self,ih]
/-- Matching lower bound: fix the first |s| positions and let all remaining positions vary.
Thus the subsequence relaxation loses exactly |s| affine dimensions, in either literal order. -/
theorem achieved (s:List Bool)(m:Nat):∃A:Finset (List Bool),
    (∀w∈A,w∈superwords s (s.length+m)) ∧ IsXor3Closed A ∧ A.card=2^m:=by
  classical
  let cube:=shortestWordsFinset (regPatFrom Bool 0 m)
  refine ⟨cube.image (fun w=>s++w),?_,?_,?_⟩
  · intro w hw;obtain ⟨t,ht,rfl⟩:=Finset.mem_image.mp hw
    have lt:=((mem_shortestWordsFinset_iff _ _).mp ht).2
    refine ⟨?_,List.sublist_append_left _ _⟩
    simpa [List.length_append,lt] using (show s.length+t.length=s.length+m from by simpa using congrArg (s.length+·) lt)
  · rintro x mx y my z mz
    obtain ⟨u,hu,rfl⟩:=Finset.mem_image.mp mx
    obtain ⟨v,hv,rfl⟩:=Finset.mem_image.mp my
    obtain ⟨w,hw,rfl⟩:=Finset.mem_image.mp mz
    exact Finset.mem_image.mpr ⟨_,shortestWordsFinset_isXor3Closed _ u hu v hv w hw,(prefix_xor _ _ _ _).symm⟩
  · rw [Finset.card_image_of_injOn (by intro x _ y _ h;exact List.append_cancel_left h)]
    simp [cube,shortestWordsFinset_card,patVars_regPatFrom_card]
end E3LiteralSubsequence
