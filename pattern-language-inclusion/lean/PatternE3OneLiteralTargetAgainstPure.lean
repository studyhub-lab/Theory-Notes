import PatternE3OriginalCounterexampleBoundary
namespace E3LiteralTargetExclusion
open PatlangInclusionDepth LiteralProjectionBoundary
private theorem fixed_mem {α:Type}(c:α)(p:List (Sym α)):
 c∈literals p ↔ Sym.const c∈p:=by
 induction p with
 | nil=>simp [literals]
 | cons t p ih=>cases t <;> simp [literals,ih]
private theorem budget {α:Type}(p:List (Sym α)):
 (patVars p).card+(literals p).length≤p.length:=by
 induction p with
 | nil=>simp [patVars,literals]
 | cons t p ih=>
   cases t with
   | const c=>simp only [patVars,literals,List.length_cons];omega
   | var x=>simp only [patVars,literals,List.length_cons]
            have h:=Finset.card_insert_le x (patVars p);omega
private theorem unique_of_exact {α:Type}[DecidableEq α](p:List (Sym α))
 (e:(patVars p).card+(literals p).length=p.length)(d:(literals p).Nodup):p.Nodup:=by
 induction p with
 | nil=>simp
 | cons t p ih=>
   cases t with
   | const c=>
     simp only [literals,List.nodup_cons] at d
     simp only [patVars,literals,List.length_cons] at e
     exact List.nodup_cons.mpr ⟨fun h=>d.1 ((fixed_mem c p).2 h),ih (by omega) d.2⟩
   | var x=>
     simp only [patVars,literals,List.length_cons] at e
     have fresh:x∉patVars p:=by
       intro h
       rw [Finset.insert_eq_of_mem h] at e
       have B:=budget p
       omega
     rw [Finset.card_insert_of_notMem fresh] at e
     exact List.nodup_cons.mpr ⟨fun h=>fresh ((mem_patVars_iff x p).2 h),ih (by omega) d⟩
private theorem pure_map {α:Type}(q:List (Sym α))(tf:IsTerminalFree q)(f:α→α){w:List α}
 (hw:w∈patLang α q):w.map f∈patLang α q:=by
 obtain ⟨h,rfl⟩:=hw
 let g:GroundSubst α:=⟨fun i=>(h.toFun i).map f,by intro i;simpa using h.nonempty i⟩
 refine ⟨g,?_⟩
 induction q with
 | nil=>rfl
 | cons t q ih=>
   cases t with
   | const c=>exact False.elim tf
   | var x=>simpa [evalPat,evalSym,g] using congrArg (fun v=>(h.toFun x).map f++v) (ih tf)
/-- A pure upper language that contains the shortest slice of any one-literal,
otherwise nonrepeating pattern must contain the ENTIRE shortest layer of that length. -/
theorem full_layer {α:Type}[DecidableEq α]{p q:List (Sym α)}{c:α}
 (one:literals p=[c])(unique:p.Nodup)(tf:IsTerminalFree q)
 (sub:shortestSlice α p⊆patLang α q)(w:List α)(len:w.length=p.length):w∈patLang α q:=by
 let idx:=p.idxOf (.const c)
 let sw:=Equiv.swap c (w.getD idx c)
 let f:Nat→α:=fun x=>sw (w.getD (p.idxOf (.var x)) c)
 have hp:p.map (evalUnitSym f)∈shortestSlice α p:=by
   exact ⟨⟨unitSubst f,evalPat_unitSubst f p⟩,by simp⟩
 have H:=pure_map q tf sw (sub hp)
 suffices E:(p.map (evalUnitSym f)).map sw=w by rwa [E] at H
 apply List.ext_getElem (by simp [len])
 intro i hi hw
 have ip:i<p.length:=by simpa using hi
 simp only [List.getElem_map]
 have ix:=unique.idxOf_getElem i ip
 cases ee:p[i] with
 | var x=>
   rw [ee] at ix
   simp only [evalUnitSym,f,ix,sw,Equiv.swap_apply_self]
   simp [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem hw]
 | const d=>
   have mc:d∈literals p:=(fixed_mem d p).2 (ee ▸ List.getElem_mem ip)
   rw [one,List.mem_singleton] at mc
   subst d
   rw [ee] at ix
   change Equiv.swap c (w.getD idx c) c=w[i]
   rw [Equiv.swap_apply_left]
   change w.getD (p.idxOf (.const c)) c=w[i]
   rw [ix];simp [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem hw]
/-- All alphabets with at least two letters, original unbounded lengths/excess;
just inclusion of the minimum-length source slice suffices. -/
theorem pure_upper_measure_lt_single_literal_length {α:Type}[DecidableEq α]{a b:α}(ne:a≠b)
 {p q:List (Sym α)}{c:α}(lit:literals p=[c])(ep:excess p=1)(tf:IsTerminalFree q)
 (eqpos:1≤excess q)(sub:shortestSlice α p⊆patLang α q):luoMeasure q<p.length:=by
 have B:=budget p
 have L:(literals p).length=1:=by simp [lit]
 have EC:(patVars p).card+(literals p).length=p.length:=by unfold excess at ep;omega
 have D:=unique_of_exact p EC (by simp [lit])
 obtain ⟨w,l,av⟩:=exists_avoiding_word_of_excess_pos ne q.length q le_rfl tf eqpos
 by_contra bad
 have le:p.length≤w.length:=by omega
 have mem:=full_layer lit D tf sub (w.take p.length) (by simp [List.length_take,Nat.min_eq_left le])
 obtain ⟨h,hh⟩:=mem
 apply av;apply hasPatFactor_of_take (k:=p.length)
 exact ⟨h,[],[],by simpa using hh.symm⟩
/-- Contrapositive on the original language, not on a projected/canonical image. -/
theorem terminal_free_exception_implies_pure_target {α:Type}[DecidableEq α]{a b:α}(ne:a≠b)
 {p q:List (Sym α)}(hp:p≠[])(e:excess q≤3)(pure:(literals q).length=0)
 (inc:patLang α p⊂patLang α q)(fail:¬luoMeasure q<luoMeasure p):literals p=[]:=by
 have E:=(E3NecessaryResidual.any_failure ne hp e inc fail)
 have EP:=E.2.2.1
 have EQ:=E.2.1
 have tf:IsTerminalFree q:=(isTerminalFree_iff_no_const q).2 (by
   intro c hc
   have hh:=(fixed_mem c q).2 hc
   rw [List.length_eq_zero_iff.mp pure] at hh
   simpa using hh)
 have B:=budget p
 have m:=luoMeasure_eq_length_add_excess p
 have L:(literals p).length≤1:=by unfold excess at EP;omega
 cases h:literals p with
 | nil=>rfl
 | cons c t=>
   have t0:t=[]:=by apply List.length_eq_zero_iff.mp;rw [h,List.length_cons] at L;omega
   rw [t0] at h
   have z:=pure_upper_measure_lt_single_literal_length ne h EP tf (by omega) (fun _ hw=>inc.1 hw.1)
   omega
end E3LiteralTargetExclusion
