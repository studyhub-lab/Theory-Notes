import PatternE3PureArbitraryMirrorEquivalence
import PatternE3PureTritInvolution
import PatternE3PureMirrorRoles
import PatternE3PureOrbitStrictTransfer
namespace E3PureOrbit
open PatlangInclusionDepth E3PureRuns E3PureOrders E3OriginalResidual E3PureReverse E3GapWeave
theorem semantic_key(r d:Nat)(ws:List (List Nat))(M:List Nat)(i g:Nat)
 (rsmall:r=2 ∨ r=3)(dsmall:d≤5)(hi:i<ws.length)(hg:g<3^d)
 (k:roleOK r d ws M i=true)(H:Keys r d ws M):
 E3AllLengths.bound (saturated r (keyAt ws i) (digits d g)):=by
 by_cases keep0:keep d M i g=true
 · exact H i hi g hg keep0
 · simp only [roleOK,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true] at k
   obtain ⟨⟨⟨hj,revJ,len⟩,bounds⟩,rel⟩:=k
   have T:=H (mir M i) hj (flipGas d g) (mirror_lt _ _) (notkept d M i g hg revJ keep0)
   rw [mirror_digits] at T
   have bb:∀x∈(keyAt ws i).reverse,x<r:=by simpa using bounds
   have S: E3AllLengths.bound (saturated r (keyAt ws i).reverse (digits d g).reverse):=by
     rcases rsmall with rfl|rfl
     · have F:(keyAt ws i).reverse=keyAt ws (mir M i):=of_decide_eq_true (by simpa only [if_pos rfl] using rel)
       rw [F];exact T
     · have v:=List.any_eq_true.mp (by simpa only [show ¬(3:Nat)=2 by decide,if_false] using rel)
       obtain ⟨p,hp,matchp⟩:=v
       exact (original_permutation p _ _ hp bb).mp (by rw [of_decide_eq_true matchp];exact T)
   have room: r+(digits d g).sum≤100:=by
     have tsum:∀u:List Nat,(∀j∈u,j≤2) → u.sum≤2*u.length:=by
       intro u;induction u with
       | nil=>simp
       | cons a u ih=>intro hb;have z:=hb a (by simp); have y:=ih (fun j m=>hb j (List.mem_cons_of_mem _ m));simp;omega
     have t:=tsum _ (digitbound d g);rw [digitlen] at t;omega
   exact raw_mirror r _ _ (by simpa [digitlen] using len) bounds room S
theorem semantic_shapes(H2:Keys 2 4 orders2 reflect2)(H3:Keys 3 5 orders3 reflect3):ShapeKeys:=by
 intro r w mid c len b
 rcases c with ⟨rfl,hw⟩|⟨rfl,hw⟩
 · have L:mid.length=4:=by have l:=all_words_valid.1 _ hw;omega
   let i:=orders2.idxOf w; let g:=encode mid
   have hi:i<orders2.length:=List.idxOf_lt_length_iff.mpr hw
   have hg:g<3^4:=by rw [←L];exact encode_lt mid b
   have e:keyAt orders2 i=w:=by simp [keyAt,i,List.getElem?_idxOf hw]
   have f:digits 4 g=mid:=by rw [←L];exact digits_of_encode mid b
   have t:=semantic_key 2 4 orders2 reflect2 i g (Or.inl rfl) (by decide) hi hg (roles2 ⟨i,hi⟩) H2
   rwa [e,f] at t
 · have L:mid.length=5:=by have l:=all_words_valid.2 _ hw;omega
   let i:=orders3.idxOf w; let g:=encode mid
   have hi:i<orders3.length:=List.idxOf_lt_length_iff.mpr hw
   have hg:g<3^5:=by rw [←L];exact encode_lt mid b
   have e:keyAt orders3 i=w:=by simp [keyAt,i,List.getElem?_idxOf hw]
   have f:digits 5 g=mid:=by rw [←L];exact digits_of_encode mid b
   have t:=semantic_key 3 5 orders3 reflect3 i g (Or.inr rfl) (by decide) hi hg (roles3 ⟨i,hi⟩) H3
   rwa [e,f] at t
theorem original_strict(H:OneKeys)(H2:Keys 2 4 orders2 reflect2)(H3:Keys 3 5 orders3 reflect3)
 {α:Type}[DecidableEq α]{a b:α}(ne:a≠b){p q:List (Sym α)}(non:p≠[])(ex:excess q≤3)(inc:patLang α p ⊂ patLang α q):
 luoMeasure q<luoMeasure p:=by
 apply original_strict_inclusion H _ ne non ex inc
 intro s _ _ h e rest
 exact original_pure (profileKeys_of_saturated (saturated_of_shapes (semantic_shapes H2 H3))) s h e rest
end E3PureOrbit