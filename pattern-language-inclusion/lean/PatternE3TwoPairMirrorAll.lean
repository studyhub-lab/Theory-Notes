import PatternE3TwoPairMirrorBlock0
import PatternE3TwoPairMirrorBlock1
import PatternE3TwoPairMirrorBlock2
import PatternE3TwoPairMirrorBlock3
import PatternE3TwoPairMirrorBlock4
import PatternE3TwoPairMirrorBlock5
import PatternE3TwoPairMirrorBlock6
import PatternE3TwoPairMirrorBlock7
import PatternE3TwoPairMirrorBlock8
namespace E3TwoPairMirror
open E3TwoPairFinite
set_option maxHeartbeats 1200000
theorem all_matches (p:Fin 5)(m:Fin 3)(g:Fin 81):compatible p m g=true:=by
  fin_cases g
  · exact at_gap_0 p m
  · exact at_gap_1 p m
  · exact at_gap_2 p m
  · exact at_gap_3 p m
  · exact at_gap_4 p m
  · exact at_gap_5 p m
  · exact at_gap_6 p m
  · exact at_gap_7 p m
  · exact at_gap_8 p m
  · exact at_gap_9 p m
  · exact at_gap_10 p m
  · exact at_gap_11 p m
  · exact at_gap_12 p m
  · exact at_gap_13 p m
  · exact at_gap_14 p m
  · exact at_gap_15 p m
  · exact at_gap_16 p m
  · exact at_gap_17 p m
  · exact at_gap_18 p m
  · exact at_gap_19 p m
  · exact at_gap_20 p m
  · exact at_gap_21 p m
  · exact at_gap_22 p m
  · exact at_gap_23 p m
  · exact at_gap_24 p m
  · exact at_gap_25 p m
  · exact at_gap_26 p m
  · exact at_gap_27 p m
  · exact at_gap_28 p m
  · exact at_gap_29 p m
  · exact at_gap_30 p m
  · exact at_gap_31 p m
  · exact at_gap_32 p m
  · exact at_gap_33 p m
  · exact at_gap_34 p m
  · exact at_gap_35 p m
  · exact at_gap_36 p m
  · exact at_gap_37 p m
  · exact at_gap_38 p m
  · exact at_gap_39 p m
  · exact at_gap_40 p m
  · exact at_gap_41 p m
  · exact at_gap_42 p m
  · exact at_gap_43 p m
  · exact at_gap_44 p m
  · exact at_gap_45 p m
  · exact at_gap_46 p m
  · exact at_gap_47 p m
  · exact at_gap_48 p m
  · exact at_gap_49 p m
  · exact at_gap_50 p m
  · exact at_gap_51 p m
  · exact at_gap_52 p m
  · exact at_gap_53 p m
  · exact at_gap_54 p m
  · exact at_gap_55 p m
  · exact at_gap_56 p m
  · exact at_gap_57 p m
  · exact at_gap_58 p m
  · exact at_gap_59 p m
  · exact at_gap_60 p m
  · exact at_gap_61 p m
  · exact at_gap_62 p m
  · exact at_gap_63 p m
  · exact at_gap_64 p m
  · exact at_gap_65 p m
  · exact at_gap_66 p m
  · exact at_gap_67 p m
  · exact at_gap_68 p m
  · exact at_gap_69 p m
  · exact at_gap_70 p m
  · exact at_gap_71 p m
  · exact at_gap_72 p m
  · exact at_gap_73 p m
  · exact at_gap_74 p m
  · exact at_gap_75 p m
  · exact at_gap_76 p m
  · exact at_gap_77 p m
  · exact at_gap_78 p m
  · exact at_gap_79 p m
  · exact at_gap_80 p m
theorem all_of_representatives
    (H:∀p m g,representative p g=true→E3AllLengths.bound (source p m g))
    (p:Fin 5)(m:Fin 3)(g:Fin 81):E3AllLengths.bound (source p m g):=by
  rcases one_side p g with a|a
  · exact H p m g a
  · exact transfer p m g (all_matches p m g) (H _ _ _ a)
end E3TwoPairMirror