import PatternE3PairCappedWindow
import PatternE3GapWeaveTrim
namespace E3PairCapped
open PatlangInclusionDepth E3CanonicalTransport E3OriginalRuns E3GapWeave E3TwoPairFinite
def cap (n:Nat):Fin 3:=⟨min 2 n,by omega⟩
def code (a b c d:Fin 3):Fin 81:=⟨a.val+3*b.val+9*c.val+27*d.val,by omega⟩
theorem digits_code (a b c d:Fin 3):
 [digit (code a b c d) 0,digit (code a b c d) 1,digit (code a b c d) 2,digit (code a b c d) 3]=[a.val,b.val,c.val,d.val]:=by
 revert a b c d;decide
theorem lw (a z i j k l:Fin 3):
 (window a z (code i j k l)).map List.length=[a.val,i.val,j.val,k.val,l.val,z.val]:=by
 have e:=digits_code i j k l
 simp only [List.cons.injEq,and_true] at e
 rcases e with ⟨e0,e1,e2,e3⟩
 have lsl:(ls a).length=a.val:=by fin_cases a <;> rfl
 have rsr:(rs z).length=z.val:=by fin_cases z <;> rfl
 simp [window,blocks,ns,e0,e1,e2,e3,lsl,rsr]
theorem take_flat (ss:List (List Nat)):((ss.map (List.take 2)).flatten).Sublist ss.flatten:=by
 induction ss with
 | nil=>simp
 | cons u us ih=>simpa using (List.take_sublist 2 u).append ih
/-- Single finite receipt lifted to arbitrary original variable names and six arbitrarily
long singleton runs. The four interior trits are derived from the lists, not supplied by an oracle. -/
theorem raw_one_signature
 (p:Fin 5)(m:Fin 3)(b:Bool)(x y:Nat)(u i j k l v:List Nat)
 (ND:(x::y::([u,i,j,k,l,v]:List (List Nat)).flatten).Nodup)
 (H:E3AllLengths.bound (source p m (code (cap i.length) (cap j.length) (cap k.length) (cap l.length)))):
 E3AllLengths.bound (around (rawCore x y b p m) [u,i,j,k,l,v]):=by
 let ss:List (List Nat):=[u,i,j,k,l,v]
 let gs:=code (cap i.length) (cap j.length) (cap k.length) (cap l.length)
 let a:=cap u.length
 let z:=cap v.length
 let t:=signed b p m
 have k0:∀c∈patVars t,c=0 ∨ c=1:=by cases b <;> fin_cases p <;> fin_cases m <;> decide
 have tlen:(rawCore x y b p m).length=5:=by cases b <;> fin_cases p <;> fin_cases m <;> rfl
 have ff:E3TwoPairFinite.rep 0 1=id:=by funext w;by_cases h:w=0 <;> by_cases j':w=1 <;> simp [rep,h,j']
 have rid:ren (rep 0 1) t=t:=by rw [ff];induction t with
                                    | nil=>rfl
                                    | cons s tl ih=>cases s <;> simp [ren,renSym] at ih ⊢ <;> exact ih
 have bnd:E3AllLengths.bound (around (ren (rep 0 1) t) (window a z gs)):=by
   rw [rid];exact at_template p m gs H b a z
 have fnd:(x::y::((ss.map (List.take 2)).flatten)).Nodup:=ND.sublist (.cons₂ _ (.cons₂ _ (take_flat ss)))
 have lens:(window a z gs).map List.length=(ss.map (List.take 2)).map List.length:=by simp [a,z,gs,ss,lw,cap]
 have small: E3AllLengths.bound (around (rawCore x y b p m) (ss.map (List.take 2))):=
   (two_marked t k0 0 1 x y (window a z gs) _ (ref_nodup a z gs) fnd lens).mp bnd
 obtain ⟨nx,nynd⟩:=List.nodup_cons.mp ND
 obtain ⟨ny,nd⟩:=List.nodup_cons.mp nynd
 have sep:∀c∈ss.flatten,c∉patVars (rawCore x y b p m):=by
   intro c hc hq
   rcases core_subset x y b p m c hq with hx|hy
   · exact nx (List.mem_cons_of_mem y (hx ▸ hc))
   · exact ny (hy ▸ hc)
 exact (trim _ ss (by simp [tlen,ss]) nd sep).mpr small
end E3PairCapped
