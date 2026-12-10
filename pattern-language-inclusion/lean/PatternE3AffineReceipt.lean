import PatternStrongExcessThreeReduction
import PatternWordAffine
import PatternQuotientClassification
import PatternSemanticMatcher

namespace E3AffineReceipt
open PatlangInclusionDepth N12WordAffine
abbrev V (n:Nat) := Fin n → ZMod 2
def vector (n w:Nat):V n:=fun i=>bitVal (w.testBit i)
def word (n w:Nat):List Bool:=(List.range n).map w.testBit
private theorem getBits (n k j w:Nat)(hj:j<n):
    getBit j ((List.range' k n).map w.testBit)=w.testBit (k+j):=by
  induction n generalizing k j with
  | zero => omega
  | succ n ih =>
    rw [List.range'_succ,List.map_cons];cases j with
    | zero => simp [getBit]
    | succ j => simpa [getBit,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using ih (k+1) j (by omega)
theorem coord_word (n w:Nat):coord n (word n w)=vector n w:=by
  funext i; change bitVal (getBit i.val ((List.range n).map w.testBit))=_
  rw [List.range_eq_range',getBits n 0 i.val w i.isLt,Nat.zero_add];rfl
theorem length_word (n w:Nat):(word n w).length=n:=by simp [word]
theorem vector_zero (n:Nat):vector n 0=0:=by funext i;simp [vector,bitVal]
theorem vector_xor (n a b:Nat):vector n (a^^^b)=vector n a+vector n b:=by
  funext i;change bitVal ((a^^^b).testBit i)=bitVal (a.testBit i)+bitVal (b.testBit i)
  rw [Nat.testBit_xor];cases a.testBit i <;> cases b.testBit i <;> decide
theorem vector_unit (n:Nat)(i:Fin n):vector n (2^i.val)=Pi.single i 1:=by
  funext j;by_cases e:i=j
  · subst j;simp [vector,Nat.testBit_two_pow,bitVal]
  · have d:i.val≠j.val:=fun eq=>e (Fin.ext eq)
    simp [vector,Nat.testBit_two_pow,bitVal,d,Pi.single_apply,Ne.symm e,e]
def assemble : List Nat → Nat → Nat
  | [],_=>0
  | a::rows,mask=> (if mask.testBit 0 then a else 0) ^^^ assemble rows (mask/2)
theorem assemble_killed {n:Nat}(H:V n→ₗ[ZMod 2] ZMod 2)(rows:List Nat)
    (k:∀a∈rows,H (vector n a)=0)(mask:Nat):H (vector n (assemble rows mask))=0:=by
  induction rows generalizing mask with
  | nil=>simp [assemble,vector_zero]
  | cons a rows ih=>
    rw [assemble,vector_xor,map_add]
    have r:=ih (fun u m=>k u (List.mem_cons_of_mem a m)) (mask/2)
    rw [r,add_zero];split
    · exact k a (by simp)
    · simp [vector_zero]

def Test (q:List (Sym Bool))(a:Nat)(rows masks:List Nat):Bool:=
  let n:=q.length+2
  (a::rows).all (fun w=> !NonerasingMembership.accepts (fun _=>none) q (word n w)) &&
  (List.range n).all (fun i=>assemble (rows.map (fun u=>u^^^a)) (masks[i]?.getD 0)==2^i)
private theorem apart {a b c:ZMod 2}:a≠c→b≠c→a=b:=by
  revert a b c;decide
private theorem double (a:ZMod 2):a+a=0:=by revert a;decide
/-- Any *actual* nonerasing certificate passing the closed Boolean check bounds the true slice.
The external producer is untrusted: missing words and a right inverse to the XOR basis are checked. -/
theorem test_bound (q:List (Sym Bool))(a:Nat)(rows masks:List Nat)(ok:Test q a rows masks=true):
    HasAffineBound (q.length+2) (PatternCompressionAudit.twoStepSlice Bool q) (q.length+2-2):=by
  classical
  set n:=q.length+2
  have nn:2≤n:=by omega
  simp only [Test,Bool.and_eq_true] at ok
  obtain ⟨mis,units⟩:=ok
  have missing:∀ w∈a::rows, word n w ∉ patLang Bool q:=by
    intro w hw hm
    have yes:=(NonerasingMembership.membership_iff q (word n w)).2 hm
    have no:=List.all_eq_true.mp mis w hw
    change (!NonerasingMembership.accepts (fun _=>none) q (word n w))=true at no
    rw [yes] at no;contradiction
  have chk:∀i:Fin n,assemble (rows.map (fun u=>u^^^a)) (masks[i.val]?.getD 0)=2^i.val:=by
    intro i;exact beq_iff_eq.mp (List.all_eq_true.mp units i.val (List.mem_range.mpr i.isLt))
  refine ⟨fun w hw=>hw.2,?_⟩
  intro A sub clo
  by_cases ne:A.Nonempty
  · let len:∀ w∈A,w.length=n:=fun w hw=>(sub w hw).2
    let F:=wordFlat n A len clo
    have cardF:A.card=2^Module.finrank (ZMod 2) F.direction:=exact_flat_card n A len clo ne
    rw [cardF,Nat.pow_le_pow_iff_right (by decide : 1<(2:Nat))]
    by_contra bad
    have cq:=Submodule.finrank_quotient_add_finrank F.direction
    have dim:Module.finrank (ZMod 2) (V n)=n:=by simp [V]
    obtain ⟨u,hu⟩:=ne
    have base:coord n u∈F:=⟨u,hu,rfl⟩
    have outside:∀ w∈a::rows,vector n w∉F:=by
      rintro w hw ⟨z,hz,eq⟩
      rw [←coord_word] at eq
      have id:=coord_inj (len z hz) (length_word n w) eq
      exact missing w hw (id ▸ (sub z hz).1)
    have qm:Module.finrank (ZMod 2) ((V n)⧸F.direction)=0 ∨ Module.finrank (ZMod 2) ((V n)⧸F.direction)=1:=by
      change Module.finrank (ZMod 2) ((Fin n→ZMod 2)⧸F.direction)=0 ∨ Module.finrank (ZMod 2) ((Fin n→ZMod 2)⧸F.direction)=1
      change Module.finrank (ZMod 2) (Fin n→ZMod 2)=n at dim
      change ¬Module.finrank (ZMod 2) F.direction≤n-2 at bad
      omega
    rcases qm with zero|one
    · obtain ⟨H,_,eq⟩:=N12Quotient.exact_syndrome_fiber F (coord n u) base 0 zero
      exact outside a (by simp) ((eq _).2 (Subsingleton.elim _ _))
    · obtain ⟨G,onto,eq⟩:=N12Quotient.exact_syndrome_fiber F (coord n u) base 1 one
      let H:V n→ₗ[ZMod 2]ZMod 2:=(LinearMap.proj 0).comp G
      have diff:∀w∈a::rows,H (vector n w)≠H (coord n u):=by
        intro w hw same; apply outside w hw;apply (eq _).2
        funext j;have ej:j=0:=Subsingleton.elim _ _;subst j;exact same
      have constant:∀w∈rows,H (vector n w)=H (vector n a):=fun w hw=>
        apart (diff w (by simp [hw])) (diff a (by simp))
      have kill:∀v∈rows.map (fun u=>u^^^a),H (vector n v)=0:=by
        intro v m;obtain ⟨w,hw,rfl⟩:=List.mem_map.mp m
        rw [vector_xor,map_add,constant w hw,double]
      have singles:∀i:Fin n,H (Pi.single i 1)=0:=by
        intro i;rw [←vector_unit,←chk i];exact assemble_killed H _ kill _
      have Hzero:H=0:=by
        apply (Pi.basisFun (ZMod 2) (Fin n)).ext
        intro i;simpa using singles i
      exact diff a (by simp) (by rw [Hzero];rfl)
  · simp [Finset.not_nonempty_iff_eq_empty.mp ne]
theorem tested_e3 (q:List (Sym Bool))(he:excess q=3)(a:Nat)(rows masks:List Nat)
    (ok:Test q a rows masks=true):E3AllLengths.bound q:=by
  have bound:=test_bound q a rows masks ok
  have le:(patVars q).card≤q.length:=patVars_card_le_length q
  unfold excess at he
  have count:q.length+2-2=(patVars q).card+3:=by omega
  simpa only [E3AllLengths.bound,←count] using bound
end E3AffineReceipt
