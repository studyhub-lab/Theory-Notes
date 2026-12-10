import PatternE3TwoPairFinite
import PatternE3SourceReversal
namespace E3TwoPairMirror
open PatlangInclusionDepth E3CanonicalTransport E3TwoPairFinite
def mp (p:Fin 5):Fin 5:=⟨4-p.val,by omega⟩
def digit (g:Fin 81)(j:Nat):Nat:=g.val/3^j%3
def mg (g:Fin 81):Fin 81:=⟨27*digit g 0 + 9*digit g 1 + 3*digit g 2 + digit g 3,by
  have L:∀j,digit g j<3:=fun j=>Nat.mod_lt _ (by decide)
  have a:=L 0;have b:=L 1;have c:=L 2;have d:=L 3;omega⟩
def rho (q r:List Mark)(x:Nat):Nat:=
 match r[q.idxOf (.var x)]? with | some (.var y)=>y | _=>0
def compatible (p:Fin 5)(m:Fin 3)(g:Fin 81):Bool:=
 let q:=(source p m g).reverse
 let r:=source (mp p) m (mg g)
 decide (∀j∈patVars q,rho r q (rho q r j)=j) && decide (ren (rho q r) q=r)
theorem transfer (p:Fin 5)(m:Fin 3)(g:Fin 81)(v:compatible p m g=true)
    (h:E3AllLengths.bound (source (mp p) m (mg g))):E3AllLengths.bound (source p m g):=by
  apply E3SourceReversal.transfer
  simp only [compatible,Bool.and_eq_true,decide_eq_true_eq] at v
  have Z:=transport _ _ _ v.1
  rw [v.2] at Z
  exact Z.mp h
set_option maxRecDepth 100000
set_option maxHeartbeats 18000000
def representative (p:Fin 5)(g:Fin 81):Bool:=
 decide (g.val < (mg g).val ∨ (g.val=(mg g).val ∧ p.val≤(mp p).val))
theorem one_side (p:Fin 5)(g:Fin 81):representative p g=true ∨ representative (mp p) (mg g)=true:=by
  revert p g; decide
end E3TwoPairMirror
