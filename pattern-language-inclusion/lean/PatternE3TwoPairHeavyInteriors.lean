import PatternE3TwoPairMirrorBlock8
import PatternE3TwoPairTopP0
import PatternE3TwoPairTopP1
import PatternE3TwoPairTopP2
import PatternE3PairSignatureLift
namespace E3PairCapped
open E3TwoPairFinite E3TwoPairMirror E3GapWeave
theorem all_top (p:Fin 5)(m:Fin 3):E3AllLengths.bound (source p m 80):=by
 fin_cases p
 · exact fixed_0_80 m
 · exact fixed_1_80 m
 · exact fixed_2_80 m
 · exact transfer _ m 80 (at_gap_80 _ m) (fixed_1_80 m)
 · exact transfer _ m 80 (at_gap_80 _ m) (fixed_0_80 m)
/-- Once each interior run has at least two elements, *every* additional fresh singleton is
allowed, independently in all four interior and both exterior runs and at either literal value. -/
theorem many_singletons (p:Fin 5)(m:Fin 3)(b:Bool)(x y:Nat)(u i j k l v:List Nat)
 (nd:(x::y::([u,i,j,k,l,v]:List (List Nat)).flatten).Nodup)
 (hi:2 ≤ i.length)(hj:2 ≤ j.length)(hk:2 ≤ k.length)(hl:2 ≤ l.length):
 E3AllLengths.bound (around (rawCore x y b p m) [u,i,j,k,l,v]):=by
 apply raw_one_signature p m b x y _ _ _ _ _ _ nd
 have e:code (cap i.length) (cap j.length) (cap k.length) (cap l.length)=80:=by
   apply Fin.ext;simp [code,cap,Nat.min_eq_left hi,Nat.min_eq_left hj,Nat.min_eq_left hk,Nat.min_eq_left hl]
 rw [e];exact all_top p m
end E3PairCapped
