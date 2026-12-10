import PatternE3UncappedFour
namespace E3OneLiteral
open PatlangInclusionDepth E3OriginalRuns E3FourCopies
def mark (x:Nat)(b:Bool)(pos j:Fin 4):Sym Bool:=if j=pos then .const b else .var x
def inner (p:Fin 4)(b:Bool)(i j k:Fin 3):List (Sym Bool):=
  [mark 0 b p 0]++gap 2 i++[mark 0 b p 1]++gap 4 j++[mark 0 b p 2]++gap 6 k++[mark 0 b p 3]
end E3OneLiteral
