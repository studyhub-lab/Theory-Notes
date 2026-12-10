import PatternE3TwoPairMirrorBase
namespace E3TwoPairMirror
set_option maxRecDepth 60000
set_option maxHeartbeats 18000000
theorem at_gap_0 (p:Fin 5)(m:Fin 3):compatible p m 0=true:=by
  revert p m;decide
theorem at_gap_1 (p:Fin 5)(m:Fin 3):compatible p m 1=true:=by
  revert p m;decide
theorem at_gap_2 (p:Fin 5)(m:Fin 3):compatible p m 2=true:=by
  revert p m;decide
theorem at_gap_3 (p:Fin 5)(m:Fin 3):compatible p m 3=true:=by
  revert p m;decide
theorem at_gap_4 (p:Fin 5)(m:Fin 3):compatible p m 4=true:=by
  revert p m;decide
theorem at_gap_5 (p:Fin 5)(m:Fin 3):compatible p m 5=true:=by
  revert p m;decide
theorem at_gap_6 (p:Fin 5)(m:Fin 3):compatible p m 6=true:=by
  revert p m;decide
theorem at_gap_7 (p:Fin 5)(m:Fin 3):compatible p m 7=true:=by
  revert p m;decide
theorem at_gap_8 (p:Fin 5)(m:Fin 3):compatible p m 8=true:=by
  revert p m;decide
end E3TwoPairMirror
