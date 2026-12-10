import PatternLiteralProjection
namespace SingleOccurrenceOrder
open PatlangInclusionDepth LiteralProjectionBoundary
def names {α:Type} : List (Sym α) → List Nat
  | [] => []
  | .const _ :: p => names p
  | .var x :: p => x :: names p
theorem names_mem {α:Type}(x:Nat)(p:List (Sym α)):x∈names p ↔ x∈patVars p:=by
  induction p with | nil=>simp [names,patVars] | cons a p ih=>cases a <;> simp [names,patVars,ih]
def residual {α:Type}[DecidableEq α](n:List α)(a:α):List α :=
  match n with | [] => [] | b::t => if a=b then t else b::t
theorem one_prefix {α:Type}[DecidableEq α](n w:List α)(a:α):
    n.Sublist (a::w) ↔ (residual n a).Sublist w :=by
  cases n with
  | nil=>simp [residual]
  | cons b t=>by_cases e:a=b
              · subst a; simp [residual,List.cons_sublist_cons]
              · rw [List.sublist_cons_iff]; simp [residual,e,Ne.symm e]
theorem fresh_prefix {α:Type}[DecidableEq α](b c:α)(bc:b≠c)(n:List α):
    ∃ a:α,residual n a=n:=by
  cases n with
  | nil=>exact ⟨b,rfl⟩
  | cons x t=>by_cases e:x=b
              · subst x;exact ⟨c,by simp [residual,Ne.symm bc]⟩
              · exact ⟨b,by simp [residual,Ne.symm e]⟩
/-- A legal shortest substitution chosen adversarially for one fixed target subsequence.
It exists without needing an a priori unused terminal in the alphabet. -/
theorem choose_shortest {α:Type}[DecidableEq α](b c:α)(bc:b≠c)
    (p:List (Sym α))(hp:(names p).Nodup)(n:List α):
    ∃ h:GroundSubst α,(evalPat h p).length=p.length ∧
      (n.Sublist (evalPat h p) ↔ n.Sublist (literals p)):=by
  induction p generalizing n with
  | nil => exact ⟨neutral b,rfl,Iff.rfl⟩
  | cons s p ih => cases s with
    | const x =>
      obtain ⟨h,hl,he⟩:=ih hp (residual n x)
      refine ⟨h,?_,?_⟩
      · change (x::evalPat h p).length = p.length+1; simp [hl]
      · change n.Sublist (x::evalPat h p) ↔ n.Sublist (x::literals p)
        exact (one_prefix _ _ _).trans (he.trans (one_prefix _ _ _).symm)
    | var x =>
      obtain ⟨fresh,tail⟩:=List.nodup_cons.mp hp
      obtain ⟨a,hn⟩:=fresh_prefix b c bc n
      obtain ⟨h,hl,he⟩:=ih tail n
      let g:GroundSubst α:=⟨fun y=>if y=x then [a] else h.toFun y,by
        intro y; by_cases hy:y=x <;> simp [hy,h.nonempty]⟩
      have cp:evalPat g p=evalPat h p:=evalPat_congr_on_vars (by
        intro y hy;have ny:y≠x:=by rintro rfl;exact fresh ((names_mem _ _).2 hy)
        simp [g,ny])
      have reg:evalPat g (Sym.var x::p)=a::evalPat h p:=by
        change g.toFun x ++ evalPat g p = _;rw [cp];simp [g]
      refine ⟨g,?_,?_⟩
      · rw [reg];simp [hl]
      · change n.Sublist (evalPat g (Sym.var x::p)) ↔ n.Sublist (literals p)
        rw [reg,one_prefix,hn]; exact he
/-- Exact subsequence order is necessary when each source variable occurs once. -/
theorem all_literals_necessary {α:Type}[DecidableEq α](b c:α)(bc:b≠c)
    (p q:List (Sym α))(hp:(names p).Nodup)(hs:shortestSlice α p ⊆ patLang α q):
    (literals q).Sublist (literals p):=by
  obtain ⟨h,hl,H⟩:=choose_shortest b c bc p hp (literals q)
  obtain ⟨g,hg⟩:=hs (show evalPat h p∈shortestSlice α p from ⟨⟨h,rfl⟩,hl⟩)
  apply H.1;rw [←hg];exact literal_subword _ _
end SingleOccurrenceOrder
