import PatternTrueLayoutDispatch
namespace PatternOriginalPrefixDebt
open PatlangInclusionDepth PatternActualMatchBudget PatternTrueLayoutDispatch E3ShortPureBank
/-- Prefix sums of TWO real allocated units, including the case the indices
coincide. This is exactly the shift counted by the finite bank's gap branch. -/
theorem two_prefix (G:List Nat)(x y:Fin G.length)
 (h:∀i:Fin G.length,G.get i=(if i=x then 1 else 0)+(if i=y then 1 else 0))
 (j:Nat)(hj:j≤G.length):
 (G.take j).sum=(if x.val<j then 1 else 0)+(if y.val<j then 1 else 0):=by
 induction j with
 | zero=>simp
 | succ j ih=>
   have lt:j<G.length:=by omega
   rw [List.take_succ_eq_append_getElem lt,List.sum_append,ih (by omega)]
   have here:=h ⟨j,lt⟩
   change G[j]=(if (⟨j,lt⟩:Fin G.length)=x then 1 else 0)+(if (⟨j,lt⟩:Fin G.length)=y then 1 else 0) at here
   simp only [List.sum_cons,List.sum_nil,Nat.add_zero]
   simp only [Fin.ext_iff] at here
   rw [here]
   split_ifs <;> omega
theorem zero_prefix (G:List Nat)(h:∀i:Fin G.length,G.get i=0)(j:Nat)(hj:j≤G.length):
 (G.take j).sum=0:=by
 induction j with
 | zero=>simp
 | succ j ih=>
   have s:j<G.length:=by omega
   rw [List.take_succ_eq_append_getElem s,List.sum_append,ih (by omega)]
   simpa using h ⟨j,s⟩
theorem actual_prefix {α:Type}(g:GroundSubst α)(u:List Nat)(z:List (Nat×List Nat))(o:List Nat)
 (names:Nat→Nat)(ids:z.map Prod.fst=o.map names)(j:Nat):
 scalar (debt g) (splice u (z.take j)) =
 scalar (debt g ∘ names) (o.take j) + ((gapMass g u z).take (j+1)).sum:=by
 rw [splice_mass]
 have marks:(z.take j).map Prod.fst=(o.take j).map names:=by simpa using congrArg (List.take j) ids
 rw [marks];simp [scalar,gapMass,List.map_map,Function.comp_def]
/-- When all three doubled-class debts are zero, all canonical class debts
are zero on every prefix (the original class names are arbitrary). -/
theorem zero_mark_prefix (o:List Nat)(ok:o∈canonicalOrders)(f:Nat→Nat)
 (H:∀i:Fin 3,f i=0)(j:Nat):scalar f (o.take j)=0:=by
 have total:=PatternActualMatchBudget.three_pairs_weight o ok f
 have H0:f 0=0:=H 0
 have H1:f 1=0:=H 1
 have H2:f 2=0:=H 2
 rw [H0,H1,H2] at total
 have eq:scalar f o=scalar f (o.take j)+scalar f (o.drop j):=by simp [scalar,←List.sum_append,←List.map_append]
 omega
/-- A true length+2 match which allocated its two units to gaps moves the
j-th marked variable by exactly the two BEFORE-or-at indicators, not an upper
bound or a shift computed by matching a synthetic program. -/
theorem actual_gap_shift {α:Type}(g:GroundSubst α)(u:List Nat)(z:List (Nat×List Nat))(o:List Nat)
 (names:Nat→Nat)(ok:o∈canonicalOrders)(ids:z.map Prod.fst=o.map names)
 (m:∀i:Fin 3,clsDebt g names i=0)(x y:Fin (gapMass g u z).length)
 (h:∀i:Fin (gapMass g u z).length,(gapMass g u z).get i=(if i=x then 1 else 0)+(if i=y then 1 else 0))
 (j:Nat)(hj:j≤z.length):
 scalar (debt g) (splice u (z.take j))=(if x.val≤j then 1 else 0)+(if y.val≤j then 1 else 0):=by
 rw [actual_prefix g u z o names ids j,zero_mark_prefix o ok (debt g ∘ names) m j,Nat.zero_add,
 two_prefix _ x y h (j+1) (by simpa [gapMass] using hj)]
 simp only [Nat.lt_succ_iff]
end PatternOriginalPrefixDebt
