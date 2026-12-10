import PatternE3PureOrbitDispatch
namespace E3PureOrbit
open E3PureOrders E3GapWeave
def roleOK(r d:Nat)(ws:List (List Nat))(M:List Nat)(i:Nat):Bool:=
 let j:=mir M i;let w:=keyAt ws i;let u:=keyAt ws j
 decide (j<ws.length ∧ mir M j=i ∧ w.length=d+1) && w.all (fun k=>decide (k<r)) &&
 (if r=2 then decide (w.reverse=u) else perms.any (fun p=>decide (w.reverse.map (decode p)=u)))
theorem roles2:∀i:Fin 10,roleOK 2 4 orders2 reflect2 i.val=true:=by decide
theorem roles3:∀i:Fin 15,roleOK 3 5 orders3 reflect3 i.val=true:=by decide
end E3PureOrbit