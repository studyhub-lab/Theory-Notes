import PatternE3TwoPairSourceParse
import PatternE3TwoPairContiguousCore
namespace E3PairParse
open PatlangInclusionDepth E3CanonicalTransport E3TwoPairFinite
def enc:Tag→Fin 4 | .A=>0 | .B=>1 | .lit false=>2 | .lit true=>3
def dec (i:Fin 4):Tag:=if i=0 then .A else if i=1 then .B else if i=2 then .lit false else .lit true
theorem undo(t:Tag):dec (enc t)=t:=by cases t with | A=>rfl | B=>rfl | lit b=>cases b <;> rfl
def classify (sw:Bool):E3GapWeave.S→Tag
 | .const b=>.lit b
 | .var j=>if (decide (j=0) != sw) then .A else .B
def model (sw b:Bool)(p:Fin 5)(m:Fin 3):List Tag:=(signed b p m).map (classify sw)
theorem enum5 (a b c d e:Fin 4)
 (A:([dec a,dec b,dec c,dec d,dec e]:List Tag).count .A=2)
 (B:([dec a,dec b,dec c,dec d,dec e]:List Tag).count .B=2):
 ∃(sw lit:Bool)(p:Fin 5)(m:Fin 3),[dec a,dec b,dec c,dec d,dec e]=model sw lit p m:=by
 fin_cases a <;> revert b c d e <;> decide
theorem identify (ks:List Tag)(h:ks.length=5)(A:ks.count .A=2)(B:ks.count .B=2):
 ∃(sw lit:Bool)(p:Fin 5)(m:Fin 3),ks=model sw lit p m:=by
 obtain ⟨a,b,c,d,e,rfl⟩:∃a b c d e,ks=[a,b,c,d,e]:=by
   cases ks with | nil=>simp at h | cons a l=>
    cases l with | nil=>simp at h | cons b l=>
     cases l with | nil=>simp at h | cons c l=>
      cases l with | nil=>simp at h | cons d l=>
       cases l with | nil=>simp at h | cons e l=>cases l <;> simp_all
 simpa only [undo] using
   (enum5 (enc a) (enc b) (enc c) (enc d) (enc e) (by simpa only [undo] using A) (by simpa only [undo] using B))
theorem model_source (x y:Nat)(sw b:Bool)(p:Fin 5)(m:Fin 3):
 (model sw b p m).map (tok x y)=rawCore (if sw then y else x) (if sw then x else y) b p m:=by
 cases sw <;> cases b <;> fin_cases p <;> fin_cases m <;> rfl
end E3PairParse
