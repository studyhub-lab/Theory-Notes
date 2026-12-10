import Mathlib.Tactic
namespace E3ShortPureBank
abbrev Edge:=Nat×Nat
def bitsOK (w:Nat)(edges:List Edge):Bool:=
 edges.any (fun e=>(w.testBit e.1)!=(w.testBit e.2))
def gaps (n:Nat):List Nat:=(List.range 5).map (fun i=>1+n/2^i%2)
def positions:List Nat→List Nat
 | []=>[0]
 | a::s=>0::(positions s).map (a+·)
def whereFirst (o:List Nat)(v:Nat):Nat:=o.idxOf v
def whereLast (o:List Nat)(v:Nat):Nat:=o.length-1-o.reverse.idxOf v
def edges (o pos:List Nat)(shift:Nat→Nat)(long:Option Nat):List Edge:=
 (List.range 3).flatMap (fun v=>
   let a:=whereFirst o v
   let b:=whereLast o v
   let x:=pos.getD a 0+shift a
   let y:=pos.getD b 0+shift b
   if long=some v then [(x,y),(x+1,y+1)] else [(x,y)])
def gapsLive (g:List Nat):List Nat:=0::((List.range 5).filter (fun i=>decide (1<g.getD i 0))).map (·+1)++[6]
def scenarios (o g:List Nat):List (List Edge):=
 let b:=positions g
 let S:=gapsLive g
 let pair:=(S.flatMap fun x=>(S.filter (x≤·)).map (fun y=>
   edges o b (fun j=>(if x≤j then 1 else 0)+(if y≤j then 1 else 0)) none))
 pair++(List.range 3).map (fun v=>
   edges o b (fun j=>(if whereFirst o v<j then 1 else 0)+(if whereLast o v<j then 1 else 0)) (some v))
def good (o g:List Nat)(u v:Nat):Bool:=
 (scenarios o g).all (fun E=>bitsOK u E && bitsOK v E && bitsOK (Nat.xor u v) E)
def rowOK (o:List Nat)(w:List (Nat×Nat)):Bool:=
 decide (w.length=32) && (List.range 32).all (fun i=>
   let s:=w.getD i (0,0)
   good o (gaps i) s.1 s.2)
theorem original_row (o:List Nat)(w:List (Nat×Nat))(H:rowOK o w=true)
 (i:Nat)(hi:i<32):
 good o (gaps i) (w.getD i (0,0)).1 (w.getD i (0,0)).2=true:=by
 simp only [rowOK,Bool.and_eq_true,List.all_eq_true,List.mem_range] at H
 exact H.2 i hi
end E3ShortPureBank

namespace E3ShortPureBank
def w001122:List (Nat×Nat):=[(4,32),(16,153),(32,153),(64,492),(4,153),(128,492),(128,433),(256,665),(4,46),(16,492),(46,492),(665,433),(4,153),(681,99),(652,681),(1070,99),(4,46),(46,153),(46,492),(64,1004),(4,153),(652,1004),(433,923),(1937,1564),(4,46),(16,1004),(46,1004),(1004,879),(4,665),(652,946),(1242,923),(3118,1976)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 2000000 in
theorem complete_001122 : rowOK [0,0,1,1,2,2] w001122=true:=by decide
end E3ShortPureBank
