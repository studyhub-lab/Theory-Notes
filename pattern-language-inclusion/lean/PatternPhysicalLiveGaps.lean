import PatternBankGeometry
namespace PatternPhysicalLiveGaps
open PatlangInclusionDepth PatternActualMatchBudget PatternTrueLayoutDispatch E3ShortPureBank
abbrev Seg:=Nat×List Nat
/-- Each unit actually allocated to a singleton gap lies in the live slot list
used by the finite bank. A physical interior gap cannot absorb even one unit
unless it contains at least one named source token. Exterior slots are allowed. -/
theorem actual_positive_live (g:GroundSubst Bool)(u:List Nat)(z:List Seg)(sz:z.length=6)
 (m:Nat)(vals:∀k:Fin 5,(gaps m).getD k.val 0=min 2 (1+(z[k.val]'(by omega)).2.length))
 (x:Fin (gapMass g u z).length)(pos:0<(gapMass g u z).get x):x.val∈gapsLive (gaps m):=by
 have sx:x.val<7:=by have t:=x.isLt;simpa [gapMass,sz] using t
 by_cases at0:x.val=0
 · simp [gapsLive,at0]
 by_cases at6:x.val=6
 · simp [gapsLive,at6]
 let i:=x.val-1
 have zi:i<z.length:=by dsimp [i];omega
 have i5:i<5:=by dsimp [i];omega
 have si:i+1=x.val:=by dsimp [i];omega
 have v:(gapMass g u z).get x=scalar (debt g) z[i].2:=by
   have asD:(gapMass g u z).getD x.val 0=scalar (debt g) z[i].2:=by
     rw [←si];simp [gapMass,List.getD_eq_getElem?_getD,List.getElem?_eq_getElem zi]
   simpa [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem x.isLt] using asD
 have ne:z[i].2≠[]:=no_extra_in_empty g _ (v ▸ pos)
 have plus:0<z[i].2.length:=List.length_pos_iff.mpr ne
 have V:(gaps m).getD i 0=min 2 (1+z[i].2.length):=vals ⟨i,i5⟩
 have live:1<(gaps m).getD i 0:=by rw [V];exact lt_min (by decide) (by omega)
 change x.val∈(0::((List.range 5).filter (fun i=>decide (1<(gaps m).getD i 0))).map (·+1)++[6])
 simp only [List.mem_append,List.mem_cons,List.mem_map,List.mem_filter,List.mem_range,decide_eq_true_eq,List.mem_singleton]
 exact Or.inl (Or.inr ⟨i,⟨i5,live⟩,si⟩)
end PatternPhysicalLiveGaps
