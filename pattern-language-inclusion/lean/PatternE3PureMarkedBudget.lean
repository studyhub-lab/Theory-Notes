import PatternE3PureOriginalRunParser
namespace E3PureRuns
open PatlangInclusionDepth E3OriginalRuns E3PairRaw
def remove (xs s:List Nat):List Nat:=s.filter (· ∉xs)
theorem remove_step(x:Nat)(xs s:List Nat):remove (x::xs) s=remove xs (s.filter (· !=x)):=by
 induction s with
 | nil=>rfl
 | cons a s ih=>by_cases m:a=x <;> by_cases n:a∈xs <;> simp [remove,m,n] at ih ⊢ <;> exact ih
theorem remove_budget(xs s:List Nat)(nd:xs.Nodup)(live:∀x∈xs,x∈s):
 (remove xs s).length+(xs.map s.count).sum=s.length ∧
 (patVars (sy (remove xs s))).card+xs.length=(patVars (sy s)).card:=by
 induction xs generalizing s with
 | nil=>simp [remove]
 | cons x xs ih=>
   obtain ⟨nx,nd'⟩:=List.nodup_cons.mp nd
   let u:=s.filter (· !=x)
   have X:=live x (by simp)
   obtain ⟨card',len'⟩:=diff_on_remove s x X
   have keep:∀y∈xs,y≠x:=by intro y h e;exact nx (e ▸ h)
   have live':∀y∈xs,y∈u:=by intro y hy; have ys:=live y (List.mem_cons_of_mem _ hy);simp [u,ys,keep y hy]
   have same:xs.map u.count=xs.map s.count:=by
     apply List.map_congr_left
     intro y hy;apply List.count_filter; simpa using keep y hy
   obtain ⟨l,c⟩:=ih u nd' live'
   rw [same] at l;rw [remove_step]
   change (remove xs u).length+(s.count x+(xs.map s.count).sum)=s.length ∧
    (patVars (sy (remove xs u))).card+(xs.length+1)=(patVars (sy s)).card
   change (patVars (sy u)).card+1=(patVars (sy s)).card at card'
   change u.length+s.count x=s.length at len';omega
/-- The marked names exhaust all repeated-variable surplus. It follows, not as an input assumption,
that each other source variable occurs exactly once. -/
theorem exclusive(xs s:List Nat)(nd:xs.Nodup)(live:∀x∈xs,x∈s)
 (budget:(xs.map s.count).sum+(patVars (sy s)).card=s.length+xs.length):
 ∀i∈s,i∉xs→s.count i=1:=by
 obtain ⟨l,c⟩:=remove_budget xs s nd live
 have eu:(patVars (sy (remove xs s))).card=(remove xs s).length:=by omega
 have N:=List.nodup_iff_count_eq_one.mp (E3RawCountFour.zero_nodup _ eu)
 intro i hi nx
 have mi:i∈remove xs s:=by simp [remove,hi,nx]
 have t:=N i mi;simpa [remove,List.count_filter,nx] using t
end E3PureRuns