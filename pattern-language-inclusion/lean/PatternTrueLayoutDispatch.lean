import PatternActualMatchBudget
namespace PatternTrueLayoutDispatch
open PatlangInclusionDepth PatternActualMatchBudget E3ShortPureBank
def gapMass {α:Type}(g:GroundSubst α)(u:List Nat)(z:List (Nat×List Nat)):List Nat:=
 (u::z.map Prod.snd).map (scalar (debt g))
def clsDebt {α:Type}(g:GroundSubst α)(names:Nat→Nat)(i:Fin 3):Nat:=debt g (names i.val)
theorem source_layouts {α:Type}(g:GroundSubst α)(u:List Nat)(z:List (Nat×List Nat))(names:Nat→Nat)(o:List Nat)
 (valid:o∈canonicalOrders)(ids:z.map Prod.fst=o.map names)
 (len:(evalPat g (spell (splice u z))).length=(splice u z).length+2):
 let d:=clsDebt g names
 let G:=gapMass g u z
 ((∀i,d i=0) ∧ ∃x y:Fin G.length,∀j,G.get j=(if j=x then 1 else 0)+(if j=y then 1 else 0)) ∨
 (∃x:Fin 3,(∀i,d i=if i=x then 1 else 0) ∧ ∀j:Fin G.length,G.get j=0):=by
 let d:=clsDebt g names
 let G:=gapMass g u z
 have gs:(∑ i:Fin G.length,G.get i)=G.sum:=by rw [Fin.sum_univ_def];simp
 have vs:(∑ i:Fin 3,d i)=debt g (names 0)+debt g (names 1)+debt g (names 2):=by
   simp [d,clsDebt,Fin.sum_univ_succ,Nat.add_assoc]
 have h:2*(∑ i:Fin 3,d i)+(∑ i:Fin G.length,G.get i)=2:=by
   rw [gs,vs];exact actual_budget g u z names o valid ids len
 exact E3HomogeneousAlloc.layouts 3 G.length d G.get h
theorem no_extra_in_empty {α:Type}(g:GroundSubst α)(s:List Nat)(e:0<scalar (debt g) s):s≠[]:=by
 intro k;subst s;change 0<0 at e;omega
/-- In an actual spelling, the offset of the named occurrence following the
first segments is literally the accumulated variable debts of those segments. -/
theorem true_marked_bit {α:Type}(g:GroundSubst α)(u:List Nat)(before after:List (Nat×List Nat))
 (x:Nat)(post:List Nat)(h:Nat)(lt:h<(g.toFun x).length):
 let pre:=splice u before
 let whole:=splice u (before++(x,post)::after)
 (evalPat g (spell whole))[pre.length+scalar (debt g) pre+h]?=(g.toFun x)[h]? :=by
 let pre:=splice u before
 let tail:=post++after.flatMap (fun c=>c.1::c.2)
 have spec:splice u (before++(x,post)::after)=pre++(x::tail):=by
   simp [pre,splice,tail,List.append_assoc]
 have form:spell (α:=α) (pre++(x::tail))=spell pre++((Sym.var x)::spell tail):=by simp [spell]
 change (evalPat g (spell (splice u (before++(x,post)::after))))[pre.length+scalar (debt g) pre+h]?=_
 rw [spec,form,evalPat_append,evalPat_cons]
 change (evalPat g (spell pre)++(g.toFun x++evalPat g (spell tail)))[pre.length+scalar (debt g) pre+h]?=_
 rw [←true_length g pre,List.getElem?_append_right (by omega)]
 simpa only [Nat.add_sub_cancel_left] using (List.getElem?_append_left (l₂:=evalPat g (spell tail)) lt)
end PatternTrueLayoutDispatch
