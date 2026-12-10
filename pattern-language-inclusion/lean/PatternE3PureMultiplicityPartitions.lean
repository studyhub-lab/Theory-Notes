import PatternE3OneLiteralHistogram
import PatternE3OneLiteralLift
namespace E3PairRaw
open PatlangInclusionDepth E3OriginalRuns E3CanonicalTransport E3UncappedFour
theorem survive_count (s:List Nat)(x y k:Nat)(p:0<k)(c:(s.filter (· !=x)).count y=k):
 x≠y ∧ s.count y=k:=by
 have M:y∈s.filter (· !=x):=List.count_pos_iff.mp (by omega)
 have ne:x≠y:=by rintro rfl;simpa using M
 exact ⟨ne,by simpa [List.count_filter,ne.symm] using c⟩
/-- All three, and only the three possible repeated-variable multiplicity partitions
for a literal-free raw binary pattern of excess three. The names and total length are free. -/
theorem pure_histogram(q:List (Sym Bool))(h:excess q=3)
 (pure:(LiteralProjectionBoundary.literals q).length=0):
 (∃x,q.count (.var x)=4) ∨ (∃x y,x≠y ∧ q.count (.var x)=3 ∧ q.count (.var y)=2) ∨
 (∃x y z,x≠y ∧ x≠z ∧ y≠z ∧ q.count (.var x)=2 ∧ q.count (.var y)=2 ∧ q.count (.var z)=2):=by
 let s:=names q
 have L:s.length=q.length:=by change (names q).length=q.length;rw [E3OneLiteralOriginal.tokens_length q,pure,Nat.add_zero]
 have C:patVars (sy s)=patVars q:=name_vars q
 unfold excess at h
 have gap:s.length=(patVars (sy s)).card+3:=by rw [C];omega
 obtain ⟨x,c⟩:=surplus_repeat s (by omega)
 let r:=s.filter (· !=x)
 have X:x∈s:=List.count_pos_iff.mp (by omega)
 obtain ⟨cd,ln⟩:=diff_on_remove s x X
 change (patVars (sy r)).card+1=(patVars (sy s)).card at cd
 change r.length+s.count x=s.length at ln
 have R:(patVars (sy r)).card≤r.length:=by simpa [sy] using patVars_card_le_length (sy r)
 by_cases c4:s.count x=4
 · exact Or.inl ⟨x,(name_count q x).symm.trans c4⟩
 by_cases c3:s.count x=3
 · obtain ⟨y,d⟩:=surplus_repeat r (by omega)
   have Y:y∈r:=List.count_pos_iff.mp (by omega)
   obtain ⟨cd',ln'⟩:=diff_on_remove r y Y
   have P:(patVars (sy (r.filter (· !=y)))).card≤(r.filter (· !=y)).length:=by simpa [sy] using patVars_card_le_length (sy (r.filter (· !=y)))
   have d2:r.count y=2:=by omega
   obtain ⟨xy,cy⟩:=survive_count s x y 2 (by decide) d2
   exact Or.inr (Or.inl ⟨x,y,xy,(name_count q x).symm.trans c3,(name_count q y).symm.trans cy⟩)
 have c2:s.count x=2:=by omega
 have rd:r.length=(patVars (sy r)).card+2:=by omega
 let q':List (Sym Bool):=.const false::sy r
 have sy_names (u:List Nat):names (sy u)=u:=by induction u with | nil=>rfl | cons j u ih=>simpa [names,sy] using congrArg (List.cons j) ih
 have nq:names q'=r:=by change names (sy r)=r;exact sy_names r
 have cx' (j:Nat):(q'.count (.var j))=r.count j:=by rw [←name_count q' j,nq]
 have eq':excess q'=3:=by simp only [q',excess,patVars,List.length_cons,sy,List.length_map] at rd ⊢;omega
 have one:q'.length=(names q').length+1:=by rw [nq];simp [q',sy]
 rcases histogram3 q' eq' one with ⟨y,cy⟩|⟨y,z,yz,cy,cz⟩
 · rw [cx'] at cy;obtain ⟨xy,cs⟩:=survive_count s x y 3 (by decide) cy
   exact Or.inr (Or.inl ⟨y,x,xy.symm,(name_count q y).symm.trans cs,(name_count q x).symm.trans c2⟩)
 · rw [cx'] at cy cz
   obtain ⟨xy,sy'⟩:=survive_count s x y 2 (by decide) cy
   obtain ⟨xz,sz'⟩:=survive_count s x z 2 (by decide) cz
   exact Or.inr (Or.inr ⟨x,y,z,xy,xz,yz,(name_count q x).symm.trans c2,(name_count q y).symm.trans sy',(name_count q z).symm.trans sz'⟩)
end E3PairRaw