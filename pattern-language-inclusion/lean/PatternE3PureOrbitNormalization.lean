import PatternE3PureSaturatedEdges
import PatternE3SourceReversal
namespace E3PureOrbit
open PatlangInclusionDepth E3GapWeave E3PureRuns E3CanonicalTransport
def firstCode(q:List (Sym Bool)):=ren (names q).idxOf q
theorem firstCode_transfer(q:List (Sym Bool)):
 E3AllLengths.bound (firstCode q) ↔ E3AllLengths.bound q:=by
 apply transport q (names q).idxOf (decode (names q))
 intro x hx
 have k:x∈names q:=(mem_names x q).mpr hx
 exact (show decode (names q) ((names q).idxOf x)=x by simp [decode,List.getElem?_idxOf k])
def linked (r:Nat)(w mid u gs:List Nat):Bool:=
 decide (firstCode (saturated r w mid).reverse=firstCode (saturated r u gs))
theorem reversal_key(r:Nat)(w mid u gs:List Nat)(ck:linked r w mid u gs=true)
 (H:E3AllLengths.bound (saturated r u gs)):E3AllLengths.bound (saturated r w mid):=by
 apply E3SourceReversal.transfer
 apply (firstCode_transfer _).mp
 have eq:firstCode (saturated r w mid).reverse=firstCode (saturated r u gs):=of_decide_eq_true ck
 rw [eq];exact (firstCode_transfer _).mpr H
def digits:Nat→Nat→List Nat
 | 0,_=>[]
 | d+1,g=>g%3::digits d (g/3)
def encode :List Nat→Nat
 | []=>0
 | x::xs=>x+3*encode xs
theorem digits_of_encode(xs:List Nat)(b:∀i∈xs,i≤2):digits xs.length (encode xs)=xs:=by
 induction xs with
 | nil=>rfl
 | cons x xs ih=>
   have bx:=b x (by simp)
   have h:=ih (fun i hi=>b i (List.mem_cons_of_mem _ hi))
   have m:(x+3*encode xs)%3=x:=by omega
   have d:(x+3*encode xs)/3=encode xs:=by omega
   simpa [digits,encode,m,d] using congrArg (List.cons x) h
theorem encode_lt(xs:List Nat)(b:∀i∈xs,i≤2):encode xs<3^xs.length:=by
 induction xs with
 | nil=>decide
 | cons x xs ih=>
   have bx:=b x (by simp)
   have h:=ih (fun i hi=>b i (List.mem_cons_of_mem _ hi))
   simp only [encode,List.length_cons,pow_succ];omega
end E3PureOrbit