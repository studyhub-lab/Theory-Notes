import PatternE3MarkedRuns
namespace E3MarkedParse
open PatlangInclusionDepth E3CanonicalTransport E3MarkedRuns E3OriginalRuns E3UncappedFour
def parse (x:Nat):List (Sym Bool)→List Nat × Pairs
  | []=>([],[])
  | a::q=>let (u,ps):=parse x q
          match a with
          | .const b=>([],(some b,u)::ps)
          | .var j=>if j=x then ([],(none,u)::ps) else (j::u,ps)
theorem parse_spec (x:Nat)(q:List (Sym Bool)):
    let (u,ps):=parse x q
    sy u++tail x ps=q ∧ u++pool ps=(names q).filter (· !=x) ∧
    (keys ps).count none=q.count (.var x) ∧
    (keys ps).length+(names q).length=q.length+q.count (.var x):=by
  induction q with
  | nil=>simp [parse,sy,tail,pool,names,keys]
  | cons a q ih=>
    dsimp only at ih ⊢
    generalize eq:parse x q=z at ih ⊢
    obtain ⟨u,ps⟩:=z
    rcases ih with ⟨src,free,rep,ln⟩
    rw [parse,eq]
    cases a with
    | const b=>
      simp [tail,tok,sy,pool,names,keys,List.count_cons] at src free rep ln ⊢
      exact ⟨src,free,rep,by omega⟩
    | var j=>
      by_cases e:j=x
      · subst j;simp [tail,tok,sy,pool,names,keys,List.count_cons] at src free rep ln ⊢
        exact ⟨src,free,rep,by omega⟩
      · simp [e,tail,tok,sy,pool,names,keys,List.count_cons,beq_iff_eq] at src free rep ln ⊢
        exact ⟨src,free,rep,by omega⟩

theorem fresh (q:List (Sym Bool))(x:Nat)(he:excess q=3)(hx:q.count (.var x)=3)
    (hc:q.length=(names q).length+1):(x::(names q).filter (· !=x)).Nodup:=by
  let s:=names q
  have c:s.count x=3:=(name_count q x).trans hx
  have m:x∈s:=List.count_pos_iff.mp (by omega)
  have F:=E3RawCountFour.eraseFacts x s
  have N:x∉patVars (sy (s.filter (· !=x))):=by simp [mem_sy]
  have C:=congrArg Finset.card F.2
  rw [Finset.card_insert_of_notMem N,Finset.insert_eq_of_mem ((mem_sy x s).2 m)] at C
  have L:=F.1
  have W:patVars (sy s)=patVars q:=name_vars q
  rw [W] at C
  change q.length=s.length+1 at hc
  unfold excess at he
  have eqc:(patVars (sy (s.filter (· !=x)))).card=(s.filter (· !=x)).length:=by
    dsimp [s] at c C L hc ⊢
    omega
  exact List.nodup_cons.mpr ⟨by simp,E3RawCountFour.zero_nodup _ eqc⟩

def atPos (b:Bool)(p i:Fin 4):Atom:=if i=p then some b else none
theorem four_tags (ks:List Atom)(L:ks.length=4)(C:ks.count none=3):
    ∃(b:Bool)(p:Fin 4),ks=[atPos b p 0,atPos b p 1,atPos b p 2,atPos b p 3]:=by
  obtain ⟨a,b,c,d,rfl⟩:∃a b c d,ks=[a,b,c,d]:=by
    cases ks with | nil=>simp at L | cons a l=>
      cases l with | nil=>simp at L | cons b l=>
        cases l with | nil=>simp at L | cons c l=>
          cases l with | nil=>simp at L | cons d l=>
            cases l <;> simp_all
  cases a <;> cases b <;> cases c <;> cases d <;> simp [List.count_cons] at C
  all_goals first | exact ⟨_,0,by rfl⟩ | exact ⟨_,1,by rfl⟩ | exact ⟨_,2,by rfl⟩ | exact ⟨_,3,by rfl⟩
end E3MarkedParse
