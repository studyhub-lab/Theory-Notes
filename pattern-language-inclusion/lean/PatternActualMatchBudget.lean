import PatternOriginalOccurrenceCoordinates
import PatternTwoExtraAllocations
import PatternE3AllShortPureCertificates
namespace PatternActualMatchBudget
open PatlangInclusionDepth E3ShortPureBank
def spell {α:Type}(s:List Nat):List (Sym α):=s.map Sym.var
def debt {α:Type}(g:GroundSubst α)(x:Nat):Nat:=(g.toFun x).length-1
def scalar (f:Nat→Nat)(s:List Nat):Nat:=(s.map f).sum
theorem true_length {α:Type}(g:GroundSubst α)(s:List Nat):
 (evalPat g (spell s)).length=s.length+scalar (debt g) s:=by
 induction s with
 | nil=>rfl
 | cons x s ih=>
   have pos:=List.length_pos_iff.mpr (g.nonempty x)
   change ((g.toFun x)++evalPat g (spell s)).length = s.length+1+(debt g x + scalar (debt g) s)
   rw [List.length_append,ih];unfold debt;omega
def splice (lead:List Nat)(z:List (Nat×List Nat)):List Nat:=
 lead++z.flatMap (fun c=>c.1::c.2)
theorem splice_mass (f:Nat→Nat)(u:List Nat)(z:List (Nat×List Nat)):
 scalar f (splice u z)=scalar f (z.map Prod.fst) +
 ((u::z.map Prod.snd).map (scalar f)).sum:=by
 have app (x y:List Nat):scalar f (x++y)=scalar f x+scalar f y:=by simp [scalar]
 have aux (ls:List (Nat×List Nat)):
   scalar f (ls.flatMap (fun c=>c.1::c.2))=scalar f (ls.map Prod.fst)+((ls.map Prod.snd).map (scalar f)).sum:=by
   induction ls with
   | nil=>rfl
   | cons a s ih=>
     rcases a with ⟨x,v⟩
     change scalar f ((x::v)++s.flatMap _) = (f x+scalar f (s.map Prod.fst))+(scalar f v+((s.map Prod.snd).map (scalar f)).sum)
     rw [app,ih];change (f x+scalar f v)+_ = _;omega
 unfold splice;rw [app,aux,List.map_cons,List.sum_cons];ac_rfl
theorem three_pairs_weight (o:List Nat)(valid:o∈canonicalOrders)(f:Nat→Nat):
 scalar f o=2*(f 0+f 1+f 2):=by
 simp only [canonicalOrders,List.mem_cons,List.not_mem_nil,or_false] at valid
 rcases valid with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
  simp [scalar] <;> omega
/-- The budget is DERIVED from positive images on original named variables.
The initial/exterior/interior singleton lists remain arbitrary lengths. -/
theorem actual_budget {α:Type}(g:GroundSubst α)(u:List Nat)(z:List (Nat×List Nat))(names:Nat→Nat)(o:List Nat)
 (valid:o∈canonicalOrders)(ids:z.map Prod.fst=o.map names)
 (len:(evalPat g (spell (splice u z))).length=(splice u z).length+2):
 2*(debt g (names 0)+debt g (names 1)+debt g (names 2))+
 ((u::z.map Prod.snd).map (scalar (debt g))).sum=2:=by
 rw [true_length,splice_mass,ids] at len
 have base:=three_pairs_weight o valid (debt g ∘ names)
 have w:scalar (debt g) (o.map names)=2*(debt g (names 0)+debt g (names 1)+debt g (names 2)):=by
   simpa [scalar,List.map_map,Function.comp_def] using base
 rw [w] at len;omega
end PatternActualMatchBudget
