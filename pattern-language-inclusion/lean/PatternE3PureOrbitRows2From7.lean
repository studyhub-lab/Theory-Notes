import PatternE3PureOrbitDispatch
namespace E3PureOrbit
open E3PureOrders
set_option maxRecDepth 100000
set_option maxHeartbeats 40000000
theorem row_2_7:∀g:Fin 81,linkTest 2 4 orders2 reflect2 7 g.val=true:=by decide
theorem row_2_8:∀g:Fin 81,linkTest 2 4 orders2 reflect2 8 g.val=true:=by decide
theorem row_2_9:∀g:Fin 81,linkTest 2 4 orders2 reflect2 9 g.val=true:=by decide
end E3PureOrbit