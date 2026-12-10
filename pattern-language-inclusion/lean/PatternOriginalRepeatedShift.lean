import PatternOriginalPrefixDebt
namespace PatternOriginalRepeatedShift
open PatlangInclusionDepth PatternActualMatchBudget PatternTrueLayoutDispatch PatternOriginalPrefixDebt E3ShortPureBank
private theorem class_members (o:List Nat)(ok:o∈canonicalOrders):
 ∀v∈o,v<3:=by
 simp only [canonicalOrders,List.mem_cons,List.not_mem_nil,or_false] at ok
 rcases ok with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
   simp <;> omega
theorem prefix_count (o:List Nat)(ok:o∈canonicalOrders)(v:Fin 3)(j:Fin 6):
 (o.take j.val).count v.val=(if whereFirst o v.val<j.val then 1 else 0)+(if whereLast o v.val<j.val then 1 else 0):=by
 simp only [canonicalOrders,List.mem_cons,List.not_mem_nil,or_false] at ok
 rcases ok with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
    revert v j <;> decide
private theorem indicator (s:List Nat)(v:Nat):scalar (fun i=>if i=v then 1 else 0) s=s.count v:=by
 induction s with
 | nil=>rfl
 | cons x xs ih=>
    by_cases eq:x=v <;> simp [scalar,List.count_cons,eq,ih,beq_iff_eq] at *
    all_goals omega
theorem actual_class_shift {α:Type}(g:GroundSubst α)(u:List Nat)(z:List (Nat×List Nat))(o:List Nat)
 (names:Nat→Nat)(ok:o∈canonicalOrders)(ids:z.map Prod.fst=o.map names)
 (x:Fin 3)(m:∀i:Fin 3,clsDebt g names i=if i=x then 1 else 0)
 (h:∀i:Fin (gapMass g u z).length,(gapMass g u z).get i=0)
 (j:Fin 6)(hj:j.val≤z.length):
 scalar (debt g) (splice u (z.take j.val))=
 (if whereFirst o x.val<j.val then 1 else 0)+(if whereLast o x.val<j.val then 1 else 0):=by
 rw [actual_prefix g u z o names ids j.val,zero_prefix _ h (j.val+1) (by simpa [gapMass] using hj),Nat.add_zero,←prefix_count o ok x j]
 rw [←indicator (o.take j.val) x.val]
 unfold scalar;congr 1;apply List.map_congr_left
 intro k hk;have low:=class_members o ok k (List.mem_of_mem_take hk)
 have a:=m ⟨k,low⟩
 simpa [clsDebt,Fin.ext_iff,Function.comp_def] using a
end PatternOriginalRepeatedShift
