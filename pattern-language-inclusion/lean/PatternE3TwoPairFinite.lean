import PatternE3WidthCertificate
namespace E3TwoPairFinite
open PatlangInclusionDepth
abbrev Mark:=PatlangInclusionDepth.Sym Bool
def four (m:Fin 3):List Mark:=
 if m=0 then [.var 0,.var 0,.var 1,.var 1] else if m=1 then [.var 0,.var 1,.var 0,.var 1] else [.var 0,.var 1,.var 1,.var 0]
def order (p:Fin 5)(m:Fin 3):List Mark:=(four m).take p.val++[.const false]++(four m).drop p.val
def putGaps:Nat→List Mark→List Nat→List Mark
 | _,[],_=>[]
 | _,a::l,[]=>a::l
 | j,a::l,b::r=>a::((List.range b).map (fun i=>.var (5+2*j+i)))++putGaps (j+1) l r
def source (p:Fin 5)(m:Fin 3)(g:Fin 81):List Mark:=
 [.var 3,.var 4]++putGaps 0 (order p m) ((List.range 4).map (fun i=>g.val/3^i%3))++[.var 13,.var 14]
end E3TwoPairFinite
