import PatternE3GapWeave
namespace E3PairParse
open PatlangInclusionDepth E3CanonicalTransport E3OriginalRuns E3GapWeave
inductive Tag where | A | B | lit (b:Bool)
 deriving DecidableEq,Repr
abbrev Seg:=Tag × List Nat
def tok (x y:Nat):Tag→S | .A=>.var x | .B=>.var y | .lit b=>.const b
def tags (s:List Seg):List Tag:=s.map Prod.fst
def gaps (s:List Seg):List (List Nat):=s.map Prod.snd
def emit (x y:Nat):List Seg→List S
 | []=>[]
 | (a,u)::s=>tok x y a::(sy u++emit x y s)
def scan (x y:Nat):List S→List Nat × List Seg
 | []=>([],[])
 | a::q=>let (u,s):=scan x y q
         match a with
         | .const b=>([],(.lit b,u)::s)
         | .var k=>if k=x then ([],(.A,u)::s) else if k=y then ([],(.B,u)::s) else (k::u,s)
def retained (x y:Nat)(s:List Nat):List Nat:=(s.filter (· !=x)).filter (· !=y)
theorem specifications (x y:Nat)(xy:x≠y)(q:List S):
 let (u,s):=scan x y q
 sy u++emit x y s=q ∧ u++(gaps s).flatten=retained x y (names q) ∧
 (tags s).count .A =q.count (.var x) ∧ (tags s).count .B=q.count (.var y) ∧
 (tags s).length+(names q).length=q.length+q.count (.var x)+q.count (.var y):=by
 induction q with
 | nil=>simp [scan,emit,sy,gaps,tags,names,retained]
 | cons a q ih=>
   dsimp only at ih ⊢
   generalize e:scan x y q=z at ih ⊢
   obtain ⟨u,s⟩:=z
   obtain ⟨out,sp,ca,cb,len⟩:=ih
   simp only [Prod.fst,Prod.snd] at out sp ca cb len
   simp only [tags,List.length_map] at len
   rw [scan,e]
   cases a with
   | const b=>simp [emit,sy,gaps,tags,tok,names,List.count_cons,out,sp,ca,cb] <;> exact ⟨out,sp,ca,cb,by unfold names at len;omega⟩
   | var j=>
     by_cases hx:j=x
     · subst j
       simp [emit,sy,gaps,tags,tok,names,retained,List.count_cons,xy,xy.symm,out,ca,cb] at sp ⊢ <;> exact ⟨out,sp,ca,cb,by unfold names at len;omega⟩
     · by_cases hy:j=y
       · subst j
         simp [emit,sy,gaps,tags,tok,names,retained,List.count_cons,xy,xy.symm,out,ca,cb] at sp ⊢ <;> exact ⟨out,sp,ca,cb,by unfold names at len;omega⟩
       · simp [emit,sy,gaps,tags,tok,names,retained,List.count_cons,hx,hy,Ne.symm hx,Ne.symm hy,out,ca,cb] at sp ⊢ <;> exact ⟨out,sp,ca,cb,by unfold names at len;omega⟩
theorem spell (x y:Nat)(s:List Seg):weave ((tags s).map (tok x y)) (gaps s)=emit x y s:=by
 induction s with
 | nil=>rfl
 | cons a s ih=>obtain ⟨c,u⟩:=a;change tok x y c::(sy u++weave ((tags s).map (tok x y)) (gaps s))=_;rw [ih];rfl
end E3PairParse
