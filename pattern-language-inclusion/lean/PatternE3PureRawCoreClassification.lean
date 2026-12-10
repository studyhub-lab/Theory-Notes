import PatternE3PureCountedProfiles
namespace E3PureRuns
open PatlangInclusionDepth E3OriginalRuns E3CanonicalTransport E3UncappedFour E3OriginalResidual LiteralProjectionBoundary
def coreType(r:Nat)(w:List Nat):Prop:=
 (r=2 ∧ w.count 0=3 ∧ w.count 1=2) ∨ (r=3 ∧ w.count 0=2 ∧ w.count 1=2 ∧ w.count 2=2)
def ProfileKeys:Prop:=∀r w ls,coreType r w→w.length=r+3→ls.length=w.length+1→
 (∀j∈w,j<r)→(∀j∈ls,j≤2)→E3AllLengths.bound (E3PureRuns.canonical r w ls)
/-- The finite template assumptions are on concrete original binary sources, using no arbitrary
original names or lengths. -/
theorem original_pure(P:ProfileKeys)(q:List (PatlangInclusionDepth.Sym Bool))(he:excess q=3)
 (pure:(literals q).length=0)(kind:pureRemainder q):E3AllLengths.bound q:=by
 let s:=names q
 have ln:s.length=q.length:=by change (names q).length=q.length;rw [E3OneLiteralOriginal.tokens_length q,pure,Nat.add_zero]
 have V:patVars (sy s)=patVars q:=name_vars q
 have d:s.length=(patVars (sy s)).card+3:=by unfold excess at he;rw [V];omega
 have src:sy s=q:=restore q ln
 have link(x:Nat):s.count x=q.count (.var x):=name_count q x
 rw [←src]
 rcases kind with ⟨x,y,xy,hx,hy⟩|⟨x,y,z,xy,xz,yz,hx,hy,hz⟩
 · have cx:s.count x=3:=(link x).trans hx;have cy:s.count y=2:=(link y).trans hy
   let xs:List Nat:=[x,y]
   have nd:xs.Nodup:=by simp [xs,xy]
   have xx:x∈s:=List.count_pos_iff.mp (by omega);have yy:y∈s:=List.count_pos_iff.mp (by omega)
   have live:∀i∈xs,i∈s:=by intro i hi; simp [xs] at hi;rcases hi with rfl|rfl <;> assumption
   have bud:(xs.map s.count).sum+(patVars (sy s)).card=s.length+xs.length:=by simp [xs,cx,cy];omega
   obtain ⟨w,ls,a,b,c,e,n,H⟩:=raw_finite_profile_counted xs s nd live bud d
   apply H.mpr;apply P xs.length w ls _ a b c e;left
   refine ⟨rfl,?_,?_⟩
   · simpa [xs,cx,List.idxOf_cons] using n x (by simp [xs])
   · simpa [xs,cy,xy,Ne.symm xy,List.idxOf_cons] using n y (by simp [xs])
 · have cx:s.count x=2:=(link x).trans hx;have cy:s.count y=2:=(link y).trans hy;have cz:s.count z=2:=(link z).trans hz
   let xs:List Nat:=[x,y,z]
   have nd:xs.Nodup:=by simp [xs,xy,xz,yz]
   have xx:x∈s:=List.count_pos_iff.mp (by omega);have yy:y∈s:=List.count_pos_iff.mp (by omega);have zz:z∈s:=List.count_pos_iff.mp (by omega)
   have live:∀i∈xs,i∈s:=by intro i hi; simp [xs] at hi;rcases hi with rfl|rfl|rfl <;> assumption
   have bud:(xs.map s.count).sum+(patVars (sy s)).card=s.length+xs.length:=by simp [xs,cx,cy,cz];omega
   obtain ⟨w,ls,a,b,c,e,n,H⟩:=raw_finite_profile_counted xs s nd live bud d
   apply H.mpr;apply P xs.length w ls _ a b c e;right
   refine ⟨rfl,?_,?_,?_⟩
   · simpa [xs,cx,List.idxOf_cons] using n x (by simp [xs])
   · simpa [xs,cy,xy,Ne.symm xy,List.idxOf_cons] using n y (by simp [xs])
   · simpa [xs,cz,xz,yz,Ne.symm xz,Ne.symm yz,List.idxOf_cons] using n z (by simp [xs])
theorem original_all_excess_three (H:OneKeys)(P:ProfileKeys)(q:List (PatlangInclusionDepth.Sym Bool))(he:excess q=3):
 E3AllLengths.bound q:=whole_excess_three H (fun q _ _ ex h r=>original_pure P q ex h r) q he
end E3PureRuns