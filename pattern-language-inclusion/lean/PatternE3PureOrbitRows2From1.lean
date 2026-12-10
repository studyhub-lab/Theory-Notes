import PatternE3PureOrbitDispatch
namespace E3PureOrbit
open E3PureOrders
set_option maxRecDepth 100000
set_option maxHeartbeats 40000000
theorem row_2_1:∀g:Fin 81,linkTest 2 4 orders2 reflect2 1 g.val=true:=by decide
theorem row_2_2:∀g:Fin 81,linkTest 2 4 orders2 reflect2 2 g.val=true:=by decide
theorem row_2_3:∀g:Fin 81,linkTest 2 4 orders2 reflect2 3 g.val=true:=by decide
end E3PureOrbit