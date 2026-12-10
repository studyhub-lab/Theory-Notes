import PatternE3TwoPairAllOrders
import PatternE3AlphabetReflection
import PatternE3GapTransport
import PatternE3OriginalRuns
namespace E3TwoPairFinite
open PatlangInclusionDepth E3CanonicalTransport E3FourCopies E3OriginalRuns
def edge (i:Nat):Nat:=if i=3 then 100 else if i=4 then 101 else if i=13 then 102 else if i=14 then 103 else i
def unedge (i:Nat):Nat:=if i=100 then 3 else if i=101 then 4 else if i=102 then 13 else if i=103 then 14 else i
def signed (b:Bool)(p:Fin 5)(m:Fin 3):List Mark:=
 if b then E3AlphabetReflection.pattern (order p m) else order p m
theorem fixedEnds (p:Fin 5)(m:Fin 3)(b:Bool):
    E3AllLengths.bound (L 2 (R 2 (signed b p m))):=by
  have h:=all_orders_gap0 p m
  have inj:∀a∈patVars (source p m 0),unedge (edge a)=a:=by fin_cases p <;> fin_cases m <;> decide
  have E:ren edge (source p m 0)=L 2 (R 2 (order p m)):=by fin_cases p <;> fin_cases m <;> decide
  have z:=(transport _ _ _ inj).2 h
  rw [E] at z
  cases b with
  | false=>exact z
  | true=>
    apply E3AlphabetReflection.transfer
    have eq:E3AlphabetReflection.pattern (L 2 (R 2 (signed true p m)))=L 2 (R 2 (order p m)):=by
      fin_cases p <;> fin_cases m <;> decide
    simpa [eq] using z
theorem arbitraryEnds (p:Fin 5)(m:Fin 3)(b:Bool)(a z:Fin 3):
    E3AllLengths.bound (L a (R z (signed b p m))):=by
  let q:=signed b p m
  have F:∀v∈patVars q,v=0 ∨ v=1:=by cases b <;> fin_cases p <;> fin_cases m <;> decide
  have fresh:∀v:Nat,2≤v→v∉patVars q:=by intro v h e;rcases F v e with J|J <;> omega
  apply peelL
  · fin_cases z <;> first | exact fresh 100 (by decide) | simpa [R,patVars_append,patVars] using fresh 100 (by decide)
  · fin_cases z <;> first | exact fresh 101 (by decide) | simpa [R,patVars_append,patVars] using fresh 101 (by decide)
  have rr:E3AllLengths.bound (R z (L 2 q)):=by
    apply peelR
    · simp [L,patVars,fresh 102 (by decide)]
    · simp [L,patVars,fresh 103 (by decide)]
    · simpa [q,L,R] using fixedEnds p m b
  fin_cases z <;> exact rr
def leftNames(a:Fin 3):List Nat:=if a=2 then [100,101] else if a=1 then [101] else []
def rightNames(a:Fin 3):List Nat:=if a=2 then [102,103] else if a=1 then [102] else []
theorem spelling (a z:Fin 3)(q:List Mark):
    L a (R z q)=sy (leftNames a)++q++sy (rightNames z):=by fin_cases a <;> fin_cases z <;> simp [L,R,leftNames,rightNames,sy,List.append_assoc]
def rep (x y i:Nat):Nat:=if i=0 then x else if i=1 then y else i
def rawCore (x y:Nat)(b:Bool)(p:Fin 5)(m:Fin 3):List Mark:=ren (rep x y) (signed b p m)
theorem core_subset (x y:Nat)(b:Bool)(p:Fin 5)(m:Fin 3):
    ∀j∈patVars (rawCore x y b p m),j=x ∨ j=y:=by
  have F:∀v∈patVars (signed b p m),v=0 ∨ v=1:=by cases b <;> fin_cases p <;> fin_cases m <;> decide
  intro j h
  rw [rawCore,vars_ren] at h
  obtain ⟨i,hi,rfl⟩:=Finset.mem_image.mp h
  rcases F i hi with rfl|rfl <;> simp [rep]
end E3TwoPairFinite