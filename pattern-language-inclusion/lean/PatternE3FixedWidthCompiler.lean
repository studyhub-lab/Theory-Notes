import PatternE3ShortMatcher
namespace E3FixedWidthCompiler
open PatlangInclusionDepth
inductive Rule where | lit : Nat→Bool→Rule | eqseg : Nat→Nat→Nat→Rule deriving Repr
abbrev Layout := List Rule
abbrev Env := Nat→Option (Nat×Nat)
def put (E:Env)(x i l:Nat):Env:=fun j=>if j=x then some (i,l) else E j
def view (w:List Bool)(i l:Nat):List Bool:=(w.drop i).take l
def ok (w:List Bool):Rule→Bool
  | .lit i b=> w[i]? == some b
  | .eqseg i j l=> view w i l == view w j l
def plans (E:Env)(t k:Nat):List (Sym Bool)→List Layout
  | []=>if k=0 then [[]] else []
  | .const b::p=>(plans E (t+1) k p).map (List.cons (.lit t b))
  | .var x::p=>match E x with
    | some (i,l)=>if l-1≤k then (plans E (t+l) (k-(l-1)) p).map (List.cons (.eqseg i t l)) else []
    | none=>(List.range (k+1)).flatMap fun j=>plans (put E x t (j+1)) (t+(j+1)) (k-j) p
def Valid (E:Env)(h:GroundSubst Bool)(W:List Bool):Prop:=
  ∀x i l,E x=some (i,l)→(h.toFun x).length=l ∧ view W i l=h.toFun x
/-- Every actual original substitution yields a computed layout that accepts all its
literal/segment tests. Only this direction is needed to certify nonmembership. -/
theorem covers (p:List (Sym Bool))(h:GroundSubst Bool)(E:Env)(pre W:List Bool)(k:Nat)
    (out:W=pre++evalPat h p)(length:(evalPat h p).length=p.length+k)(ctx:Valid E h W):
    ∃c∈plans E pre.length k p,c.all (ok W)=true:=by
  induction p generalizing E pre k with
  | nil=>
    have k0:k=0:=by simpa [evalPat] using length.symm
    subst k;simp [plans]
  | cons a p ih=>
    cases a with
    | const b=>
      have L:(evalPat h p).length=p.length+k:=by simp [evalPat,evalSym] at length;omega
      have Out:W=(pre++[b])++evalPat h p:=by simpa [evalPat,evalSym,List.append_assoc] using out
      obtain ⟨c,cm,w⟩:=ih E (pre++[b]) k Out L ctx
      refine ⟨.lit pre.length b::c,?_,?_⟩
      · simp only [plans,List.mem_map];exact ⟨c,by simpa using cm,rfl⟩
      · have bit:W[pre.length]?=some b:=by rw [out,List.getElem?_append_right (le_refl _)];simp [evalPat,evalSym]
        simp [ok,bit,w]
    | var x=>
      let v:=h.toFun x
      have pos:0<v.length:=List.length_pos_iff.mpr (h.nonempty x)
      obtain ⟨j,hj⟩:∃j,v.length=j+1:=⟨v.length-1,by omega⟩
      have G:=evalPat_length_ge h p
      have Sz:v.length+(evalPat h p).length=p.length+1+k:=by simpa [v,evalPat,evalSym] using length
      have cap:j≤k:=by omega
      have L:(evalPat h p).length=p.length+(k-j):=by omega
      have Out:W=(pre++v)++evalPat h p:=by simpa [v,evalPat,evalSym,List.append_assoc] using out
      have now:view W pre.length (j+1)=v:=by
        rw [out,view];change ((pre++(v++evalPat h p)).drop pre.length).take (j+1)=v
        rw [List.drop_left,←hj,List.take_left]
      cases entry:E x with
      | none=>
        have valid:Valid (put E x pre.length (j+1)) h W:=by
          intro y i l m
          by_cases e:y=x
          · subst y;simp [put] at m;rcases m with ⟨rfl,rfl⟩;exact ⟨hj,now⟩
          · exact ctx y i l (by simpa [put,e] using m)
        obtain ⟨c,cm,w⟩:=ih (put E x pre.length (j+1)) (pre++v) (k-j) Out L valid
        refine ⟨c,?_,w⟩
        simp only [plans,entry,List.mem_flatMap]
        exact ⟨j,List.mem_range.mpr (by omega),by simpa [hj] using cm⟩
      | some pr=>
        obtain ⟨i,l⟩:=pr
        obtain ⟨hl,old⟩:=ctx x i l entry
        have H:l=j+1:=hl.symm.trans hj
        rw [H] at entry old
        obtain ⟨c,cm,w⟩:=ih E (pre++v) (k-j) Out L ctx
        refine ⟨.eqseg i pre.length (j+1)::c,?_,?_⟩
        · simp only [plans,entry,Nat.add_sub_cancel,cap,if_true,List.mem_map]
          exact ⟨c,by simpa [hj] using cm,rfl⟩
        · simp [ok,old,now,v,w]
def checked (q:List (Sym Bool))(k:Nat)(w:List Bool):Bool:=
  (plans (fun _=>none) 0 k q).any fun c=>c.all (ok w)
theorem original_implies_checked (q:List (Sym Bool))(k:Nat)(w:List Bool)
    (l:w.length=q.length+k)(m:w∈patLang Bool q):checked q k w=true:=by
  obtain ⟨h,hw⟩:=m
  have Y:=covers q h (fun _=>none) [] w k (by simp [hw]) (by simpa [hw] using l)
    (by intro x i t m;simp at m)
  simpa [checked,List.any_eq_true] using Y
end E3FixedWidthCompiler