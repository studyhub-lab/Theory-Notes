import PatternE3OneLiteralOriginalFromRepresentatives
import PatternE3PureMultiplicityPartitions
import PatternE3LiteralSubsequence
namespace E3OriginalResidual
open PatlangInclusionDepth E3CanonicalTransport LiteralProjectionBoundary
abbrev S:=PatlangInclusionDepth.Sym Bool
abbrev OneKeys:Prop:=∀p m g,E3TwoPairMirror.representative p g=true→E3AllLengths.bound (E3TwoPairFinite.source p m g)
def ix (q:List S)(x:Nat):Nat:=(names q).idxOf x
def un (q:List S)(i:Nat):Nat:=((names q)[i]?).getD 0
theorem recover(q:List S)(x:Nat)(h:x∈patVars q):un q (ix q x)=x:=by
 simp [un,ix,List.getElem?_idxOf ((mem_names x q).mpr h)]
theorem short_labels(q:List S)(h:q.length≤20):∀i∈patVars (ren (ix q) q),i<20:=by
 rw [vars_ren]
 intro i hi
 obtain ⟨z,m,rfl⟩:=Finset.mem_image.mp hi
 have k:(names q).idxOf z < (names q).length:=List.idxOf_lt_length_iff.mpr ((mem_names z q).mpr m)
 have n:=E3UncappedFour.name_length q
 change (names q).idxOf z<20;omega
theorem excess_ren(q:List S):excess (ren (ix q) q)=excess q:=by
 have same:((patVars q).image (ix q)).card=(patVars q).card:=Finset.card_image_of_injOn (by
   intro x hx y hy eq;exact (recover q x hx).symm.trans ((congrArg (un q) eq).trans (recover q y hy)))
 unfold excess;rw [vars_ren,same];simp [ren]
def pureRemainder (q:List S):Prop:=
 (∃x y,x≠y ∧ q.count (.var x)=3 ∧ q.count (.var y)=2) ∨
 (∃x y z,x≠y ∧ x≠z ∧ y≠z ∧ q.count (.var x)=2 ∧ q.count (.var y)=2 ∧ q.count (.var z)=2)
def PureKeys:Prop:=∀q:List S,q.length≤20→(∀i∈patVars q,i<20)→excess q=3→(literals q).length=0→pureRemainder q→E3AllLengths.bound q
/-- Two literally finite hypothesis families suffice for the original all-length conclusion.
This theorem does not silently assume either finite obligation has already been replayed. -/
theorem reduced_from_original_keys(H:OneKeys)(P:PureKeys):E3AllLengths.Reduced:=by
 intro q h _ len
 let r:=ren (ix q) q
 have ex:excess r=3:=(excess_ren q).trans h
 have le:r.length≤20:=by simpa [r,ren] using len
 apply (transport q (ix q) (un q) (recover q)).mp
 change E3AllLengths.bound r
 by_cases a:(literals r).length=0
 · rcases E3PairRaw.pure_histogram r ex a with ⟨x,c⟩|others
   · exact E3UncappedFour.all_original_four_occurrences r x ex c
   · exact P r le (short_labels q len) ex a others
 by_cases b:(literals r).length=1
 · exact E3PairRaw.original_literal_of_621 H r ex b
 · exact E3LiteralSubsequence.e3_any_two_literals r ex (by omega)
theorem whole_excess_three(H:OneKeys)(P:PureKeys)(q:List S)(h:excess q=3):E3AllLengths.bound q:=
 E3AllLengths.lift (reduced_from_original_keys H P) q h
theorem original_strict_inclusion(H:OneKeys)(P:PureKeys){α:Type}[DecidableEq α]{a b:α}(ne:a≠b)
 {p q:List (PatlangInclusionDepth.Sym α)}(non:p≠[])(ex:excess q≤3)(inc:patLang α p ⊂ patLang α q):
 luoMeasure q<luoMeasure p:=E3AllLengths.main_if_reduced (reduced_from_original_keys H P) ne non ex inc
end E3OriginalResidual