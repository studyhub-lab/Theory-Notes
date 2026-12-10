import PatternE3PureOrbitDispatch
namespace E3PureOrbit
open E3PureOrders
set_option maxRecDepth 100000
set_option maxHeartbeats 40000000
theorem row_3_10:∀g:Fin 243,linkTest 3 5 orders3 reflect3 10 g.val=true:=by decide
theorem row_3_11:∀g:Fin 243,linkTest 3 5 orders3 reflect3 11 g.val=true:=by decide
theorem row_3_12:∀g:Fin 243,linkTest 3 5 orders3 reflect3 12 g.val=true:=by decide
end E3PureOrbit