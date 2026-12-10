import PatternE3FixedWidthCompiler
namespace E3FixedWidthCompiler
open PatlangInclusionDepth
def atBit (n w i:Nat):Option Bool:=if i<n then some (w.testBit i) else none
theorem getWord (n w i:Nat):(E3AffineReceipt.word n w)[i]?=atBit n w i:=by
  unfold E3AffineReceipt.word atBit
  by_cases h:i<n
  · simp [List.getElem?_map,List.getElem?_range h,h]
  · rw [List.getElem?_eq_none (by simpa using Nat.le_of_not_lt h)]
    simp [h]
def quick (n w:Nat):Rule→Bool
  | .lit i b=> atBit n w i == some b
  | .eqseg i j l=>(List.range l).all fun s=> atBit n w (i+s) == atBit n w (j+s)
theorem quick_ok (n w:Nat)(r:Rule)(yes:ok (E3AffineReceipt.word n w) r=true):quick n w r=true:=by
  cases r with
  | lit i b=>simpa [ok,quick,getWord] using yes
  | eqseg i j l=>
    change (view _ i l == view _ j l)=true at yes
    have E:=beq_iff_eq.mp yes
    apply List.all_eq_true.mpr
    intro s m
    have e:=congrArg (fun a:List Bool=>a[s]?) E
    have sl:=List.mem_range.mp m
    simpa [view,List.getElem?_take_of_lt sl,List.getElem?_drop,getWord] using e
def cert (q:List (Sym Bool))(a:Nat)(rows masks:List Nat):Bool:=
  let n:=q.length+2
  let cs:=plans (fun _=>none) 0 2 q
  (a::rows).all (fun w=> !(cs.any fun c=>c.all (quick n w))) &&
  (List.range n).all (fun i=>E3AffineReceipt.assemble (rows.map (fun u=>u^^^a)) (masks[i]?.getD 0)==2^i)
theorem certified (q:List (Sym Bool))(he:excess q=3)(a:Nat)(rows masks:List Nat)
    (yes:cert q a rows masks=true):E3AllLengths.bound q:=by
  apply E3AffineReceipt.tested_e3 q he a rows masks
  simp only [cert,Bool.and_eq_true] at yes
  simp only [E3AffineReceipt.Test,Bool.and_eq_true]
  refine ⟨List.all_eq_true.mpr ?_,yes.2⟩
  intro w hw
  have N:=List.all_eq_true.mp yes.1 w hw
  change (!NonerasingMembership.accepts (fun _=>none) q (E3AffineReceipt.word (q.length+2) w))=true
  rw [Bool.not_eq_true']
  apply Bool.eq_false_iff.mpr
  intro H
  have m:=(NonerasingMembership.membership_iff q _).mp H
  have c:=original_implies_checked q 2 _ (E3AffineReceipt.length_word _ _) m
  obtain ⟨row,rm,okrow⟩:=List.any_eq_true.mp c
  have good:row.all (quick (q.length+2) w)=true:=List.all_eq_true.mpr (fun e he=>quick_ok _ _ _ (List.all_eq_true.mp okrow e he))
  have always:(plans (fun _=>none) 0 2 q).any (fun c=>c.all (quick (q.length+2) w))=true:=List.any_eq_true.mpr ⟨row,rm,good⟩
  simp [always] at N
end E3FixedWidthCompiler