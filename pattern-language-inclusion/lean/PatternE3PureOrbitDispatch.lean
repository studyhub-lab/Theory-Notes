import PatternE3PureMatchingOrders
import PatternE3PureOrbitNormalization
namespace E3PureOrbit
open PatlangInclusionDepth E3PureRuns E3PureOrders
def reflect2:List Nat:=[9,8,5,7,4,2,6,3,1,0]
def reflect3:List Nat:=[0,3,6,1,4,7,2,5,8,9,11,10,12,13,14]
def keyAt(ws:List (List Nat))(i:Nat):List Nat:=ws[i]?.getD []
def mir(M:List Nat)(i:Nat):Nat:=M[i]?.getD 0
def flipGas(d g:Nat):Nat:=encode (digits d g).reverse
def keep(d:Nat)(M:List Nat)(i g:Nat):Bool:=
 decide (g<flipGas d g ∨ (g=flipGas d g ∧ i≤mir M i))
def linkTest(r d:Nat)(ws:List (List Nat))(M:List Nat)(i g:Nat):Bool:=
 if keep d M i g then true else
 let j:=mir M i; let v:=flipGas d g
 decide (j<ws.length ∧ v<3^d) && keep d M j v &&
 linked r (keyAt ws i) (digits d g) (keyAt ws j) (digits d v)
def Keys(r d:Nat)(ws:List (List Nat))(M:List Nat):Prop:=
 ∀i<ws.length,∀g<3^d, keep d M i g=true → E3AllLengths.bound (saturated r (keyAt ws i) (digits d g))
theorem dispatched(r d:Nat)(ws:List (List Nat))(M:List Nat)
 (H:Keys r d ws M)(C:∀i<ws.length,∀g<3^d,linkTest r d ws M i g=true)
 (w mid:List Nat)(hw:w∈ws)(dl:mid.length=d)(b:∀j∈mid,j≤2):E3AllLengths.bound (saturated r w mid):=by
 let i:=ws.idxOf w;let g:=encode mid
 have hi:i<ws.length:=List.idxOf_lt_length_iff.mpr hw
 have hg:g<3^d:=by rw [←dl];exact encode_lt mid b
 have ew:keyAt ws i=w:=by simp [keyAt,i,List.getElem?_idxOf hw]
 have em:digits d g=mid:=by rw [←dl];exact digits_of_encode mid b
 rw [←ew,←em]
 by_cases h:keep d M i g=true
 · exact H i hi g hg h
 · have c:=C i hi g hg
   simp only [linkTest,if_neg h,Bool.and_eq_true,decide_eq_true_eq] at c
   exact reversal_key _ _ _ _ _ c.2 (H _ c.1.1.1 _ c.1.1.2 c.1.2)
end E3PureOrbit