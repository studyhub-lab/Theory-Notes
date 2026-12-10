import PatternE3PureOrbitDispatch
namespace E3PureOrbit
open E3PureOrders
set_option maxRecDepth 100000
set_option maxHeartbeats 40000000
theorem row_3_4:∀g:Fin 243,linkTest 3 5 orders3 reflect3 4 g.val=true:=by decide
theorem row_3_5:∀g:Fin 243,linkTest 3 5 orders3 reflect3 5 g.val=true:=by decide
theorem row_3_6:∀g:Fin 243,linkTest 3 5 orders3 reflect3 6 g.val=true:=by decide
end E3PureOrbit