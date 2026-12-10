import PatternMatchingBankScenario
import PatternHomogeneousLowerProjection
namespace PatternThreeMasksGenuineMissing
open PatlangInclusionDepth PatternActualMatchBudget PatternBankGeometry E3ShortPureBank E3HomogeneousLower
def mask (a b:Nat)(i:Fin 3):Nat:=if i=0 then a else if i=1 then b else a^^^b
theorem bit (a b j:Nat)(i:Fin 3):pr i (a.testBit j,b.testBit j)=(mask a b i).testBit j:=by
 fin_cases i <;> simp [pr,mask,Nat.testBit_xor]
theorem member (a b:Nat)(i:Fin 3):mask a b i∈[a,b,a^^^b]:=by
 fin_cases i <;> simp [mask]
/-- All three projected physical binary words miss the original upper language. -/
theorem three_absolute_nonmembers (u:List Nat)(z:List (Nat×List Nat))(sz:z.length=6)
 (o:List Nat)(ok:o∈canonicalOrders)(names:Nat→Nat)(ids:z.map Prod.fst=o.map names):
 ∃L:List (Bool×Bool),L.length=(splice u z).length+2 ∧
   ∀i:Fin 3,L.map (pr i)∉patLang Bool (spell (splice u z)):=by
 obtain ⟨m,hm,V,trans⟩:=actual_six_starts (false,false) u z sz
 obtain ⟨a,b,H⟩:=PatternEdgeBankIncompatibility.masks_for_each_genuine_layout o ok m hm
 obtain ⟨F,phys⟩:=trans (fun n=>(a.testBit n,b.testBit n))
 let n:=(splice u z).length+2
 let L:=List.ofFn (fun j:Fin n=>F j.val)
 have size:L.length=n:=by exact List.length_ofFn
 refine ⟨L,size,?_⟩
 intro i hit
 obtain ⟨g,G⟩:=hit
 have len:(evalPat g (spell (splice u z))).length=n:=by rw [G,List.length_map,size]
 have obs (j:Fin (evalPat g (spell (splice u z))).length):(evalPat g (spell (splice u z)))[j]=pr i (F j.val):=by
   have h:=congrArg (fun w:List Bool=>w[j.val]?) G
   change (evalPat g (spell (splice u z)))[j.val]?=(L.map (pr i))[j.val]? at h
   have hL:j.val<L.length:=by rw [size,←len];exact j.isLt
   rw [List.getElem?_eq_getElem j.isLt,List.getElem?_map,List.getElem?_eq_getElem hL] at h
   have eq: (evalPat g (spell (splice u z)))[j.val]=pr i (L[j.val]):=Option.some.inj h
   exact eq.trans (congrArg (pr i) (List.getElem_ofFn hL))
 obtain ⟨E,belongs,bad⟩:=PatternMatchingBankScenario.physical_match_forces_scenario g u z sz o ok names ids len m (mask a b i) V (fun j=>pr i (F j)) obs (by
   intro j h small;exact (congrArg (pr i) (phys j h small)).trans (bit _ _ _ _))
 rw [H E belongs _ (member a b i)] at bad
 contradiction
/-- In particular an arbitrary terminal-free lower pattern of excess at most
one and the critical length difference cannot be included in this upper. -/
theorem original_binary_separation (u:List Nat)(z:List (Nat×List Nat))(sz:z.length=6)
 (o:List Nat)(ok:o∈canonicalOrders)(names:Nat→Nat)(ids:z.map Prod.fst=o.map names)
 (p:List (Sym Bool))(pure:IsTerminalFree p)(ep:excess p≤1)(len:p.length=(splice u z).length+2):
 ¬patLang Bool p⊆patLang Bool (spell (splice u z)):=by
 obtain ⟨L,szL,miss⟩:=three_absolute_nonmembers u z sz o ok names ids
 obtain ⟨i,hi⟩:=original_shortest_projection p pure ep id L (szL.trans len.symm)
 intro sub
 exact miss i (sub (by simpa using hi.1))
end PatternThreeMasksGenuineMissing
