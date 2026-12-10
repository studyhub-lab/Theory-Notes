import PatternE3PureMatchingOrders
import PatternE3AllShortPureCertificates
import PatternActualMatchBudget
namespace PatternRawSixCanonical
open E3GapWeave E3ShortPureBank PatternActualMatchBudget
def tag (x y a:Nat):Nat:=if a=x then 0 else if a=y then 1 else 2
def name (x y z a:Nat):Nat:=if a=0 then x else if a=1 then y else z
def marked (s:List Nat)(x y z:Nat):List Nat:=s.filter (·∈[x,y,z])
def codes (s:List Nat)(x y z:Nat):List Nat:=(marked s x y z).map (tag x y)
theorem properties (s:List Nat)(x y z:Nat)(xy:x≠y)(xz:x≠z)(yz:y≠z):
 let w:=codes s x y z
 w.length=s.count x+s.count y+s.count z ∧ w.count 0=s.count x ∧ w.count 1=s.count y ∧ w.count 2=s.count z ∧
 (∀a∈w,a<3) ∧ w.map (name x y z)=marked s x y z:=by
 induction s with
 | nil=>simp [codes,marked]
 | cons a s ih=>
   dsimp only at ih ⊢
   rcases ih with ⟨L,C0,C1,C2,R,D⟩
   have step:codes (a::s) x y z=if a∈[x,y,z] then tag x y a::codes s x y z else codes s x y z:=by
     by_cases ha:a∈[x,y,z] <;> simp only [codes,marked,List.filter_cons,ha,decide_true,decide_false,if_true,if_false,Bool.false_eq_true,List.map_cons] <;> simp_all only [if_false,Bool.false_eq_true]
   rw [step]
   by_cases ax:a=x
   · subst a;simp [marked,tag,name,L,C0,C1,C2,D,R,List.count_cons,xy,xz,yz,Ne.symm xy,Ne.symm xz,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] <;> exact R
   by_cases ay:a=y
   · subst a;simp [marked,tag,name,L,C0,C1,C2,D,R,List.count_cons,xy,xz,yz,Ne.symm xy,Ne.symm yz,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] <;> exact R
   by_cases az:a=z
   · subst a;simp [marked,tag,name,L,C0,C1,C2,D,R,List.count_cons,xy,xz,yz,Ne.symm xz,Ne.symm yz,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] <;> exact R
   · simp [marked,L,C0,C1,C2,D,R,List.count_cons,ax,ay,az,Ne.symm ax,Ne.symm ay,Ne.symm az] <;> exact R
theorem inverse_permutation (p:List Nat)(h:p∈E3PureOrders.perms)(j:Nat)(hj:j<3):
 p.idxOf (decode p j)=j:=by
 have all:∀p∈E3PureOrders.perms,∀i:Fin 3,p.idxOf (decode p i.val)=i.val:=by decide
 exact all p h ⟨j,hj⟩
theorem flatten_eq (z:List E3PureRuns.Seg):z.flatMap (fun c=>c.1::c.2)=E3PureRuns.emit z:=by
 induction z with
 | nil=>rfl
 | cons c z ih=>rcases c with ⟨x,v⟩;simp [E3PureRuns.emit,ih]
/-- Choose the six names and their canonical order from the actual spelling;
the marked variables can have any three distinct natural-number names, and
the runs between them are unchanged, not truncated. -/
theorem raw_source (s:List Nat)(x y z:Nat)(xy:x≠y)(xz:x≠z)(yz:y≠z)
 (cx:s.count x=2)(cy:s.count y=2)(cz:s.count z=2):
 ∃u seg o f, seg.length=6 ∧ o∈canonicalOrders ∧ seg.map Prod.fst=o.map f ∧ s=splice u seg:=by
 let w:=codes s x y z
 obtain ⟨L,C0,C1,C2,R,D⟩:=properties s x y z xy xz yz
 have cnt:E3PureRuns.coreType 3 w:=Or.inr ⟨rfl,C0.trans cx,C1.trans cy,C2.trans cz⟩
 have length:w.length=6:=by change (codes s x y z).length=6;omega
 rcases E3PureOrders.all_orders 3 w cnt length R with nope|⟨_,p,pm,order⟩
 · exact False.elim (by omega)
 let f:=fun j=>name x y z (p.idxOf j)
 let o:=w.map (decode p)
 have M:o.map f=marked s x y z:=by
   rw [←D];unfold o w;rw [List.map_map];apply List.map_congr_left
   intro j hj;change name x y z (p.idxOf (decode p j))=name x y z j
   rw [inverse_permutation p pm j (R j hj)]
 obtain ⟨u,seg,scan⟩:∃u seg,E3PureRuns.scan [x,y,z] s=(u,seg):=⟨_,_,Prod.eta _ |>.symm⟩
 have spec:=E3PureRuns.split_spec [x,y,z] s;rw [scan] at spec
 rcases spec with ⟨src,marks,_⟩
 have H:seg.map Prod.fst=o.map f:=marks.trans M.symm
 have count:=congrArg List.length H
 refine ⟨u,seg,o,f,?_,order,H,?_⟩
 · simpa [o,length] using count
 · rw [←src];unfold splice;rw [flatten_eq]
end PatternRawSixCanonical
