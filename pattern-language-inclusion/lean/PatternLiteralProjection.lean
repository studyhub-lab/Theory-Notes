import PatlangInclusionDepth.DeltaOneAllExcess
namespace LiteralProjectionBoundary
open PatlangInclusionDepth
def literals {α:Type}:List (Sym α)→List α
  | []=>[]
  | .const a::t=>a::literals t
  | .var _::t=>literals t
def neutral {α:Type}(b:α):GroundSubst α:=⟨fun _=>[b],by simp⟩
theorem literal_subword {α:Type}(h:GroundSubst α)(q:List (Sym α)):
    (literals q).Sublist (evalPat h q):=by
  induction q with
  | nil=>simp [literals,evalPat]
  | cons a q ih=>cases a with
    | const c=>exact ih.cons₂ c
    | var z=>exact ih.trans (List.sublist_append_right _ _)
theorem neutral_length {α:Type}(p:List (Sym α))(b:α):(evalPat (neutral b) p).length=p.length:=by
  induction p with
  | nil=>rfl
  | cons s p ih=>cases s <;> change (List.length (_ :: evalPat (neutral b) p)) = _ <;> simp [ih]
theorem hide_variables {α:Type}(T:α→Bool)(b:α)(hidden:T b=false)(p:List (Sym α)):
    (evalPat (neutral b) p).filter T=(literals p).filter T:=by
  induction p with
  | nil=>rfl
  | cons s p ih=>cases s with
    | const c=>change (c::evalPat (neutral b) p).filter T=(c::literals p).filter T
               simp only [List.filter_cons]; rw [ih]
    | var x=>change (b::evalPat (neutral b) p).filter T=(literals p).filter T
             simp [hidden,ih]
/-- For any projection retaining only a proper subset of letters, even shortest-slice containment
forces the *ordered projected fixed terminals* of the target into those of the source. -/
theorem projected_word_necessary {α:Type}(p q:List (Sym α))(h:shortestSlice α p⊆patLang α q)
    (T:α→Bool)(neutralLetter:α)(hn:T neutralLetter=false):
    ((literals q).filter T).Sublist ((literals p).filter T):=by
  obtain ⟨g,eg⟩:=h (show evalPat (neutral neutralLetter) p∈shortestSlice α p from
    ⟨⟨neutral neutralLetter,rfl⟩,neutral_length _ _⟩)
  have sub:=(literal_subword g q).filter T
  rw [eg,hide_variables T neutralLetter hn p] at sub
  exact sub
theorem each_fixed_count_necessary {α:Type}[DecidableEq α](p q:List (Sym α))(h:shortestSlice α p⊆patLang α q)
    (a b:α)(ab:a≠b):(literals q).count a≤(literals p).count a:=by
  let T:α→Bool:=fun z=>decide (z=a)
  have sub:=projected_word_necessary p q h T b (by simp [T,Ne.symm ab])
  have e:T a=true:=by simp [T]
  simpa only [List.count_filter e] using sub.count_le a
/-- A true binary-language inclusion for which the whole fixed-terminal order reverses.
Thus an unused letter is a genuine requirement for the projected-order test. -/
def source:List (Sym Bool):=[.var 1,.var 0,.var 2,.const false,.const true,.var 3,.var 0,.var 4]
def target:List (Sym Bool):=[.var 1,.const true,.var 2,.const false,.var 3]
private theorem instantiate (l m r:List Bool)(hl:l≠[])(hm:m≠[])(hr:r≠[]):
    l++[true]++m++[false]++r∈patLang Bool target:=by
  let g:GroundSubst Bool:=⟨fun n=>if n=1 then l else if n=2 then m else r,by
    intro n; by_cases a:n=1 <;> by_cases b:n=2 <;> simp [a,b,hl,hm,hr]⟩
  exact ⟨g,by simp [g,target,evalPat,evalSym,List.append_assoc]⟩
theorem full_language_counterexample : patLang Bool source⊆patLang Bool target:=by
  rintro w ⟨h,rfl⟩
  let A:=h.toFun 1;let X:=h.toFun 0;let B:=h.toFun 2;let C:=h.toFun 3;let Z:=h.toFun 4
  have hA:A≠[]:=h.nonempty 1;have hX:X≠[]:=h.nonempty 0
  have hB:B≠[]:=h.nonempty 2;have hC:C≠[]:=h.nonempty 3;have hZ:Z≠[]:=h.nonempty 4
  have fmt:evalPat h source=A++X++B++[false,true]++C++X++Z:=by simp [A,X,B,C,Z,source,evalPat,evalSym,List.append_assoc]
  rw [fmt]
  by_cases bit:true∈X
  · obtain ⟨L,R,e⟩:=List.append_of_mem bit
    have ok:=instantiate (A++L) (R++B) (true::(C++X++Z)) (by simpa [hA]) (by simpa [hB]) (by simp)
    simpa [e,List.append_assoc] using ok
  · obtain ⟨L,R,e⟩:∃L R,X=L++false::R:=by
      apply List.append_of_mem
      cases eX:X with
      | nil=>exact (hX eX).elim
      | cons a t=>cases a <;> simp_all
    have ok:=instantiate (A++X++B++[false]) (C++L) (R++Z) (by simp) (by simpa [hC]) (by simpa [hZ])
    simpa [e,List.append_assoc] using ok
theorem whole_order_fails:¬(literals target).Sublist (literals source):=by decide
theorem literal_budget {α:Type}(p:List (Sym α)) :
    (literals p).length + (patVars p).card ≤ p.length := by
  induction p with
  | nil => simp [literals,patVars]
  | cons s p ih => cases s with
    | const c => simp only [literals,patVars,List.length_cons]; omega
    | var x =>
      by_cases hx:x ∈ patVars p
      · simp [literals,patVars,Finset.insert_eq_of_mem hx]; omega
      · simp only [literals,patVars,List.length_cons,Finset.card_insert_of_notMem hx]; omega
private theorem bool_partition (w:List Bool): w.count false+w.count true=w.length:=by
  induction w with | nil=>rfl | cons b w ih=>cases b <;> simp_all [List.count_cons, Nat.add_assoc] <;> omega
theorem shortest_forces_literal_budget (p q:List (Sym Bool))(h:shortestSlice Bool p⊆patLang Bool q):
    (literals q).length≤(literals p).length ∧ (literals q).length≤excess p:=by
  have a:=each_fixed_count_necessary p q h false true (by decide)
  have b:=each_fixed_count_necessary p q h true false (by decide)
  have c:=bool_partition (literals p); have d:=bool_partition (literals q)
  have e:=literal_budget p; unfold excess; omega
theorem low_excess_obstruction (p q:List (Sym Bool))(hp:excess p≤1)(hq:2≤(literals q).length):
    ¬shortestSlice Bool p⊆patLang Bool q:=by
  intro h; have e:=(shortest_forces_literal_budget p q h).2; omega
end LiteralProjectionBoundary
