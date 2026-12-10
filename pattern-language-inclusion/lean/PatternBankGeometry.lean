import PatternCompactSourceGaps
import PatternOriginalRepeatedShift
namespace PatternBankGeometry
open PatlangInclusionDepth PatternActualMatchBudget E3ShortPureBank E3HomogeneousWindows
abbrev Seg:=Nat×List Nat
def lengths (z:List Seg):List Nat:=z.map fun c=>1+c.2.length
theorem natural_prefix (g:List Nat)(j:Nat)(hj:j≤g.length):
 pos (fun i=>g.getD i 0) j=(g.take j).sum:=by
 induction j with
 | zero=>rfl
 | succ j ih=>
   have lt:j<g.length:=by omega
   rw [pos,ih (by omega),List.take_succ_eq_append_getElem lt,List.sum_append]
   simp [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem lt]
theorem actual_start (u:List Nat)(z:List Seg)(j:Nat)(hj:j≤z.length):
 (splice u (z.take j)).length=u.length+pos (fun i=>(lengths z).getD i 0) j:=by
 rw [natural_prefix _ _ (by simpa [lengths] using hj)]
 unfold splice lengths
 simp only [List.length_append,Nat.add_left_cancel_iff]
 rw [←List.map_take]
 induction (z.take j) with
 | nil=>rfl
 | cons a t ih=>simp [ih,Nat.add_assoc,Nat.add_comm] <;> omega
/-- From six true marked tokens with unbounded named singleton runs, find an
actual table index AND a lift of EVERY compact coloring that agrees with it
simultaneously in all three offset positions at all six original marks. -/
theorem actual_six_starts {α:Type}(fallback:α)(u:List Nat)(z:List Seg)(sz:z.length=6):
 ∃m:Nat,m<32 ∧
 (∀k:Fin 5,(gaps m).getD k.val 0=min 2 (1+(z[k.val]'(by omega)).2.length)) ∧
 (∀C:Nat→α,∃F:Nat→α,∀j:Fin 6,∀h≤2,F ((splice u (z.take j.val)).length+h)=C ((positions (gaps m)).getD j.val 0+h)):=by
 let L:Fin 5→Nat:=fun k=>(z[k.val]'(by omega)).2.length
 let d:Nat→Nat:=fun i=>(lengths z).getD i 0
 obtain ⟨m,hm,V,_⟩:=PatternCompactSourceGaps.from_true_runs L
 have values (i:Nat)(hi:i<5):d i=1+L ⟨i,hi⟩:=by
   have hz:i<z.length:=by omega
   have hd:i<(lengths z).length:=by simpa [lengths] using hz
   simp [d,L,lengths,List.getD_eq_getElem?_getD,List.getElem?_eq_getElem hz,List.getElem?_eq_getElem hd]
 have sz5:(gaps m).length=5:=by simp [gaps]
 have coords (j:Nat)(hj:j≤5):pos (E3TwoCellWindows.cut d) j=(positions (gaps m)).getD j 0:=by
   rw [PatternCompactSourceGaps.prefix_pos _ _ (by omega),←natural_prefix _ _ (by omega)]
   induction j with
   | zero=>rfl
   | succ j ih=>
     rw [pos,pos,ih (by omega)]
     congr 1
     change min 2 (d j)=(gaps m).getD j 0
     rw [values j (by omega)]
     exact (V ⟨j,by omega⟩).symm
 refine ⟨m,hm,V,?_⟩
 intro C;obtain ⟨F,H⟩:=E3TwoCellWindows.arbitrary_length_coloring fallback 6 u.length d C
 refine ⟨F,?_⟩;intro j h hh
 rw [actual_start _ _ _ (by omega),←coords j.val (by omega)]
 exact H j j.isLt h hh
end PatternBankGeometry
