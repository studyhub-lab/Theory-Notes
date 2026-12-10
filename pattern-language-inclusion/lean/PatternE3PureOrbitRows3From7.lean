import PatternE3PureOrbitDispatch
namespace E3PureOrbit
open E3PureOrders
set_option maxRecDepth 100000
set_option maxHeartbeats 40000000
theorem row_3_7:∀g:Fin 243,linkTest 3 5 orders3 reflect3 7 g.val=true:=by decide
theorem row_3_8:∀g:Fin 243,linkTest 3 5 orders3 reflect3 8 g.val=true:=by decide
theorem row_3_9:∀g:Fin 243,linkTest 3 5 orders3 reflect3 9 g.val=true:=by decide
end E3PureOrbit