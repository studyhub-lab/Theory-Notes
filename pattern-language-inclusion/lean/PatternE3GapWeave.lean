import PatternE3TwoPairUnboundedExterior
namespace E3GapWeave
open PatlangInclusionDepth E3CanonicalTransport E3OriginalRuns
abbrev S:=PatlangInclusionDepth.Sym Bool
def weave : List S → List (List Nat) → List S
 | [],_=>[]
 | a::ks,[]=>a::ks
 | a::ks,u::us=>a::(sy u++weave ks us)
def around (ks:List S):List (List Nat)→List S
 | []=>ks
 | u::us=>sy u++weave ks us
theorem map_sy (f:Nat→Nat)(u:List Nat):ren f (sy u)=sy (u.map f):=by
 simp [ren,sy,List.map_map,renSym,Function.comp_def]
theorem ren_weave (f:Nat→Nat)(ks:List S)(ss:List (List Nat)):
 ren f (weave ks ss)=weave (ren f ks) (ss.map (List.map f)):=by
 induction ks generalizing ss with
 | nil=>simp [weave,ren]
 | cons a ks ih=>cases ss with
   | nil=>rfl
   | cons u us=>
     change renSym f a::((sy u++weave ks us).map (renSym f))=_
     rw [List.map_append];change _ = renSym f a::(sy (u.map f)++weave (ren f ks) (us.map (List.map f)))
     rw [←map_sy f u,←ih];rfl
theorem ren_around (f:Nat→Nat)(ks:List S)(ss:List (List Nat)):
 ren f (around ks ss)=around (ren f ks) (ss.map (List.map f)):=by
 cases ss with
 | nil=>rfl
 | cons u us=>
   change (sy u++weave ks us).map (renSym f)=_
   rw [List.map_append];change _ = sy (u.map f)++weave (ren f ks) (us.map (List.map f))
   rw [←map_sy f u,←ren_weave];rfl
theorem mem_weave {j:Nat}(ks:List S)(ss:List (List Nat)):
 j∈patVars (weave ks ss)→j∈patVars ks ∨ j∈ss.flatten:=by
 induction ks generalizing ss with
 | nil=>simp [weave,patVars]
 | cons a ks ih=>cases ss with
   | nil=>simp [weave]
   | cons u us=>
     cases a with
     | const b=>
       simp only [weave,patVars,patVars_append,Finset.mem_union,mem_sy,List.flatten_cons,List.mem_append]
       intro h;rcases h with h|h
       · tauto
       · rcases ih us h with h|h <;> tauto
     | var v=>
       simp only [weave,patVars,Finset.mem_insert,patVars_append,Finset.mem_union,mem_sy,List.flatten_cons,List.mem_append]
       intro h;rcases h with h|h|h
       · tauto
       · tauto
       · rcases ih us h with h|h <;> tauto
theorem mem_around {j:Nat}(ks:List S)(ss:List (List Nat)):
 j∈patVars (around ks ss)→j∈patVars ks ∨ j∈ss.flatten:=by
 cases ss with
 | nil=>simp [around]
 | cons u us=>
   simp only [around,patVars_append,Finset.mem_union,mem_sy,List.flatten_cons,List.mem_append]
   intro h;rcases h with h|h
   · tauto
   · rcases mem_weave ks us h with h|h <;> tauto
/-- A whole marked order with arbitrarily many constants and arbitrarily long, independently named
singleton runs. No positional names, order of the two marked symbols, or literal values are fixed. -/
theorem two_marked (ks:List S)(binary:∀i∈patVars ks,i=0 ∨ i=1)
 (x y X Y:Nat)(ss ts:List (List Nat))(cs:(x::y::ss.flatten).Nodup)(ct:(X::Y::ts.flatten).Nodup)
 (lens:ss.map List.length=ts.map List.length):
 E3AllLengths.bound (around (ren (E3TwoPairFinite.rep x y) ks) ss) ↔
 E3AllLengths.bound (around (ren (E3TwoPairFinite.rep X Y) ks) ts):=by
 have len:ss.flatten.length=ts.flatten.length:=by simpa only [List.length_flatten] using congrArg List.sum lens
 obtain ⟨f,g,table,inv⟩:=E3GapTransport.rename _ _ cs ct (by simpa using len)
 simp only [List.map_cons,List.cons.injEq] at table
 obtain ⟨fx,fy,rest⟩:=table
 have M:=E3GapTransport.split_map f _ _ lens rest
 have mid:ren f (ren (E3TwoPairFinite.rep x y) ks)=ren (E3TwoPairFinite.rep X Y) ks:=by
   simp only [ren,List.map_map]
   apply List.map_congr_left
   intro t ht
   cases t with
   | const b=>rfl
   | var i=>rcases binary i ((var_mem ks i).mp ht) with rfl|rfl <;>
       simp [Function.comp_def,renSym,E3TwoPairFinite.rep,fx,fy]
 have iv:∀i∈patVars (around (ren (E3TwoPairFinite.rep x y) ks) ss),g (f i)=i:=by
   intro i hi;apply inv
   rcases mem_around _ _ hi with key|gap
   · rw [vars_ren] at key;obtain ⟨j,hj,rfl⟩:=Finset.mem_image.mp key
     rcases binary j hj with rfl|rfl <;> simp [E3TwoPairFinite.rep]
   · simp [gap]
 have h:=transport (around (ren (E3TwoPairFinite.rep x y) ks) ss) f g iv
 rw [ren_around,mid,M] at h;exact h.symm
end E3GapWeave
