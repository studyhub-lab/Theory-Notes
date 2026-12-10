import PatternE3PairBoundaryPeel
namespace E3PairCapped
open PatlangInclusionDepth E3OriginalRuns E3GapWeave E3TwoPairFinite
def window (a z:Fin 3)(g:Fin 81):List (List Nat):=ls a :: (blocks g++[rs z])
theorem append_last (ks:List Mark)(ss:List (List Nat))(u:List Nat)(h:ks.length=ss.length+1):
 weave ks (ss++[u])=weave ks ss++sy u:=by
 induction ks generalizing ss with
 | nil=>simp at h
 | cons a ks ih=>cases ss with
   | nil=>
     have no:ks=[]:=List.length_eq_zero_iff.mp (by simpa using h)
     simp [no,weave]
   | cons v vs=>
     have l:ks.length=vs.length+1:=by simpa using h
     simp [weave,ih vs l,List.append_assoc]
theorem klen (p:Fin 5)(m:Fin 3):(order p m).length=5:=by fin_cases p <;> fin_cases m <;> rfl
theorem ref_around (p:Fin 5)(m:Fin 3)(g:Fin 81)(a z:Fin 3):
 around (order p m) (window a z g)=sy (ls a)++body p m g++sy (rs z):=by
 change sy (ls a)++weave (order p m) (blocks g++[rs z])=_
 rw [append_last _ _ _ (by simpa [blocks] using klen p m)]
 simp [body,List.append_assoc]
theorem flip_sy (l:List Nat):E3AlphabetReflection.pattern (sy l)=sy l:=by
 induction l with
 | nil=>rfl
 | cons u us ih=>change .var u::E3AlphabetReflection.pattern (sy us)=.var u::sy us;rw [ih]
theorem flip_weave (ks:List Mark)(ss:List (List Nat)):
 E3AlphabetReflection.pattern (weave ks ss)=weave (E3AlphabetReflection.pattern ks) ss:=by
 induction ks generalizing ss with
 | nil=>rfl
 | cons k ks ih=>cases ss with
   | nil=>rfl
   | cons u us=>
     change E3AlphabetReflection.token k::((sy u++weave ks us).map E3AlphabetReflection.token)=_
     rw [List.map_append]
     change _=E3AlphabetReflection.token k::(sy u++weave (E3AlphabetReflection.pattern ks) us)
     change E3AlphabetReflection.token k::(E3AlphabetReflection.pattern (sy u)++E3AlphabetReflection.pattern (weave ks us))=_
     rw [flip_sy,ih]
theorem flip_around (ks:List Mark)(ss:List (List Nat)):
 E3AlphabetReflection.pattern (around ks ss)=around (E3AlphabetReflection.pattern ks) ss:=by
 cases ss with
 | nil=>rfl
 | cons u us=>change (sy u++weave ks us).map E3AlphabetReflection.token=_
              rw [List.map_append]
              change E3AlphabetReflection.pattern (sy u)++E3AlphabetReflection.pattern (weave ks us)=_
              rw [flip_sy,flip_weave];rfl
theorem at_template (p:Fin 5)(m:Fin 3)(g:Fin 81)(h:E3AllLengths.bound (source p m g))
 (b:Bool)(a z:Fin 3):E3AllLengths.bound (around (signed b p m) (window a z g)):=by
 have basic:E3AllLengths.bound (around (order p m) (window a z g)):=by rw [ref_around];exact both_ends p m g h a z
 cases b with
 | false=>exact basic
 | true=>apply E3AlphabetReflection.transfer
         rw [flip_around]
         change E3AllLengths.bound (around (E3AlphabetReflection.pattern (E3AlphabetReflection.pattern (order p m))) _)
         rwa [E3AlphabetReflection.twice_pattern]
theorem ref_nodup (a z:Fin 3)(g:Fin 81):(0::1::(window a z g).flatten).Nodup:=by
 fin_cases a <;> fin_cases z <;> revert g <;> decide
end E3PairCapped
