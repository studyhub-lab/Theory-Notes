import PatternE3PureOrbitDispatch
namespace E3PureOrbit
open E3PureOrders
set_option maxRecDepth 100000
set_option maxHeartbeats 20000000
theorem row_2_0 : ∀g:Fin 81,linkTest 2 4 orders2 reflect2 0 g.val=true:=by decide
theorem row_3_0 : ∀g:Fin 243,linkTest 3 5 orders3 reflect3 0 g.val=true:=by decide
end E3PureOrbit