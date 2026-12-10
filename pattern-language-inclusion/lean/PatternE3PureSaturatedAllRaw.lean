import PatternE3PureEdgeReduction
import PatternE3PureRawCoreClassification
namespace E3PureRuns
open PatlangInclusionDepth E3OriginalResidual
def SaturatedKeys:Prop:=∀r w mid,coreType r w→w.length=r+3→mid.length+1=w.length→
 (∀i∈w,i<r)→(∀i∈mid,i≤2)→E3AllLengths.bound (saturated r w mid)
theorem missing_last (s:List Nat)(ne:s≠[]):∃t z,s=t++[z]:=by
 induction s with
 | nil=>contradiction
 | cons a t ih=>
   by_cases e:t=[]
   · exact ⟨[],a,by simp [e]⟩
   · obtain ⟨u,z,eq⟩:=ih e
     exact ⟨a::u,z,by rw [eq];rfl⟩
theorem profileKeys_of_saturated (H:SaturatedKeys):ProfileKeys:=by
 intro r w ls kind lw ll mw b
 have r3:r=2 ∨ r=3:=kind.elim (fun h=>Or.inl h.1) (fun h=>Or.inr h.1)
 obtain ⟨a,tail,rfl⟩:∃a tail,ls=a::tail:=by cases ls with | nil=>simp at ll | cons a t=>exact ⟨_,_,rfl⟩
 have tne:tail≠[]:=by intro e;subst tail;simp only [List.length_cons,List.length_nil] at ll;omega
 obtain ⟨mid,z,rfl⟩:=missing_last tail tne
 have a':a≤2:=b a (by simp)
 have z':z≤2:=b z (by simp)
 have mi:∀i∈mid,i≤2:=by intro i hi;exact b i (by simp [hi])
 have mlen:mid.length+1=w.length:=by simp at ll;omega
 have c:∀m:List Nat,(∀i∈m,i≤2)→m.sum≤2*m.length:=by
   intro m;induction m with
   | nil=>simp
   | cons i m ih=>intro b;have a':=b i (by simp);have d:=ih (fun j hj=>b j (List.mem_cons_of_mem _ hj));simp;omega
 have room:r+mid.sum≤100:=by have s:=c mid mi;omega
 exact from_saturated r w mid ⟨a,by omega⟩ ⟨z,by omega⟩ mlen.symm mw mi room (H r w mid kind lw mlen mw mi)
theorem all_of_saturated_keys (H:OneKeys)(P:SaturatedKeys)(q:List (PatlangInclusionDepth.Sym Bool))(he:excess q=3):
 E3AllLengths.bound q:=original_all_excess_three H (profileKeys_of_saturated P) q he
end E3PureRuns