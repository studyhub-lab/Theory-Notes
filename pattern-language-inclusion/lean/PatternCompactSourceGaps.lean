import PatternOriginalTwoCellWindows
import PatternE3AllShortPureCertificates
namespace PatternCompactSourceGaps
open E3ShortPureBank E3HomogeneousWindows
private def code (b:Fin 5→Bool):Nat:=
 (if b 0 then 1 else 0)+(if b 1 then 2 else 0)+(if b 2 then 4 else 0)+
 (if b 3 then 8 else 0)+(if b 4 then 16 else 0)
private theorem code_locks (b:Fin 5→Bool):
 code b<32 ∧ (∀j:Fin 5,(gaps (code b)).getD j.val 0=(if b j then 2 else 1)) ∧
 ∀j:Fin 7,j.val∈gapsLive (gaps (code b))↔(j.val=0 ∨ j.val=6 ∨ ∃k:Fin 5,j.val=k.val+1 ∧ b k=true):=by
 revert b;decide
/-- Every physically possible unbounded vector of internal run lengths maps to
one real bank index. Interior slots are available iff their run is nonempty;
both exterior slots are permitted (a safe over-approximation). -/
theorem from_true_runs (L:Fin 5→Nat):∃m:Nat,m<32 ∧
 (∀j:Fin 5,(gaps m).getD j.val 0=min 2 (1+L j)) ∧
 (∀j:Fin 7,j.val∈gapsLive (gaps m)↔ j.val=0 ∨ j.val=6 ∨ ∃k:Fin 5,j.val=k.val+1 ∧ 0<L k):=by
 let b:Fin 5→Bool:=fun j=>decide (0<L j)
 obtain ⟨small,values,live⟩:=code_locks b
 refine ⟨code b,small,?_,?_⟩
 · intro j;rw [values];by_cases e:0<L j <;> simp [b,e] <;> omega
 · intro j;simpa [b] using live j
/-- The list of bank marker positions really is the prefix sum of its gaps.
It is not just a six-entry vector whose external coordinates are assumed right. -/
theorem prefix_pos (g:List Nat)(j:Nat)(h:j≤g.length):
 (positions g).getD j 0 = (g.take j).sum:=by
 induction g generalizing j with
 | nil=>
    have v:j=0:=by simpa using h
    subst j;rfl
 | cons a t ih=>
   cases j with
   | zero=>rfl
   | succ j=>
     have hj:j≤t.length:=by simpa using h
     have size:(positions t).length=t.length+1:=by
       clear h hj ih;induction t with
       | nil=>rfl
       | cons x xs k=>simp [positions,k]
     have valid:j<(positions t).length:=by omega
     change (((positions t).map (a+·)).getD j 0)=a+(t.take j).sum
     have E:=ih j hj
     have mg:j<((positions t).map (a+·)).length:=by simpa using valid
     simpa [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem valid,List.getElem?_eq_getElem mg] using congrArg (a+·) E
end PatternCompactSourceGaps
