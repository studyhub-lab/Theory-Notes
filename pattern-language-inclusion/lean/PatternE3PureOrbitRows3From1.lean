import PatternE3PureOrbitDispatch
namespace E3PureOrbit
open E3PureOrders
set_option maxRecDepth 100000
set_option maxHeartbeats 40000000
theorem row_3_1:∀g:Fin 243,linkTest 3 5 orders3 reflect3 1 g.val=true:=by decide
theorem row_3_2:∀g:Fin 243,linkTest 3 5 orders3 reflect3 2 g.val=true:=by decide
theorem row_3_3:∀g:Fin 243,linkTest 3 5 orders3 reflect3 3 g.val=true:=by decide
end E3PureOrbit