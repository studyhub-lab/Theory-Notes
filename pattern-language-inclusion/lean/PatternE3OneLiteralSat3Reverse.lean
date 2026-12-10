import PatternE3SourceReversal
namespace E3OneLiteral
open PatlangInclusionDepth E3FourCopies E3CanonicalTransport
def matchVar (q r:List (Sym Bool))(j:Nat):Nat:=
  match r[q.idxOf (.var j)]? with | some (.var k)=>k | _=>0
theorem sat3 (i j k:Fin 3):E3AllLengths.bound (L 2 (R 2 (E3OneLiteral.inner 3 false i j k))):=by
  let q:=(L 2 (R 2 (E3OneLiteral.inner 3 false i j k))).reverse
  let p:= L 2 (R 2 (E3OneLiteral.inner 0 false k j i))
  apply E3SourceReversal.transfer
  have inj:∀a∈patVars q,matchVar p q (matchVar q p a)=a:=by
    fin_cases i <;> fin_cases j <;> fin_cases k <;> decide
  have renEq:ren (matchVar q p) q=p:=by
    fin_cases i <;> fin_cases j <;> fin_cases k <;> decide
  have V:=transport q _ _ inj
  rw [renEq] at V
  exact V.mp (sat0 k j i)
end E3OneLiteral
