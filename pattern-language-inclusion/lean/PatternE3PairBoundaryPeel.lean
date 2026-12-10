import PatternE3PairCappedShape
open PatlangInclusionDepth E3OriginalRuns E3BoundaryCylinder E3BothEnds E3GapWeave E3TwoPairFinite
namespace E3PairCapped
def ls (a:Fin 3):List Nat:=if a=2 then [3,4] else if a=1 then [4] else []
def rs (a:Fin 3):List Nat:=if a=2 then [13,14] else if a=1 then [13] else []
theorem peel_left (q:List Mark)(h3:3∉patVars q)(h4:4∉patVars q)
 (h:E3AllLengths.bound (sy [3,4]++q))(a:Fin 3):E3AllLengths.bound (sy (ls a)++q):=by
 have one:=erase_fresh_left (.var 4::q) 3 (by simp [patVars,h3]) h
 have zero:=erase_fresh_left q 4 h4 one
 fin_cases a <;> first | exact zero | exact one | exact h
theorem peel_right (q:List Mark)(h13:13∉patVars q)(h14:14∉patVars q)
 (h:E3AllLengths.bound (q++sy [13,14]))(a:Fin 3):E3AllLengths.bound (q++sy (rs a)):=by
 have ht:E3AllLengths.bound ((q++[.var 13])++[.var 14]):=by simpa [sy,List.append_assoc] using h
 have one:=erase_fresh_right (q++[.var 13]) 14 (by simp [patVars,patVars_append,h14]) ht
 have zero:=erase_fresh_right q 13 h13 one
 fin_cases a <;> first | simpa [rs,sy] using zero | simpa [rs,sy] using one | simpa [rs,sy] using h
theorem both_ends (p:Fin 5)(m:Fin 3)(g:Fin 81)(h:E3AllLengths.bound (source p m g))(a z:Fin 3):
 E3AllLengths.bound (sy (ls a)++body p m g++sy (rs z)):=by
 let q:=body p m g
 have sk:∀i∈patVars q,i=0 ∨ i=1 ∨ ((5:Nat) ≤ i ∧ i ≤ 12):=fun i hi=>body_small p m g i hi
 have n3:3∉patVars q:=by intro A;rcases sk _ A with h|h|h <;> omega
 have n4:4∉patVars q:=by intro A;rcases sk _ A with h|h|h <;> omega
 have n13:13∉patVars q:=by intro A;rcases sk _ A with h|h|h <;> omega
 have n14:14∉patVars q:=by intro A;rcases sk _ A with h|h|h <;> omega
 have H:E3AllLengths.bound ((sy [3,4]++q)++sy [13,14]):=by rw [source_shape] at h;exact h
 have r:=peel_right (sy [3,4]++q) (by simp [patVars_append,mem_sy,n13])
       (by simp [patVars_append,mem_sy,n14]) H z
 have N3:3∉patVars (q++sy (rs z)):=by fin_cases z <;> simp [rs,patVars_append,mem_sy,n3]
 have N4:4∉patVars (q++sy (rs z)):=by fin_cases z <;> simp [rs,patVars_append,mem_sy,n4]
 simpa [q,List.append_assoc] using (peel_left (q++sy (rs z)) N3 N4 (by simpa [List.append_assoc] using r) a)
end E3PairCapped
