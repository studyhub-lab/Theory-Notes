import PatternE3PureRawCoreClassification
namespace E3PureOrders
open PatlangInclusionDepth E3PureRuns E3GapWeave
def orders2:List (List Nat):=[[0,0,0,1,1],[0,0,1,0,1],[0,0,1,1,0],[0,1,0,0,1],[0,1,0,1,0],[0,1,1,0,0],[1,0,0,0,1],[1,0,0,1,0],[1,0,1,0,0],[1,1,0,0,0]]
def orders3:List (List Nat):=[[0,0,1,1,2,2],[0,0,1,2,1,2],[0,0,1,2,2,1],[0,1,0,1,2,2],[0,1,0,2,1,2],[0,1,0,2,2,1],[0,1,1,0,2,2],[0,1,1,2,0,2],[0,1,1,2,2,0],[0,1,2,0,1,2],[0,1,2,0,2,1],[0,1,2,1,0,2],[0,1,2,1,2,0],[0,1,2,2,0,1],[0,1,2,2,1,0]]
def perms:List (List Nat):=[[0,1,2],[0,2,1],[1,0,2],[1,2,0],[2,0,1],[2,1,0]]
def recon (w:List Nat):Bool:=perms.any (fun p=>orders3.contains (w.map (decode p)))
set_option maxRecDepth 40000
theorem sizes:orders2.length=10 ∧ orders3.length=15 ∧ perms.length=6:=by decide
theorem class2 (a b c d e:Fin 2):
 let w:List Nat:=[a.val,b.val,c.val,d.val,e.val]
 w.count 0=3 → w.count 1=2 → w∈orders2:=by revert a b c d e;decide
theorem class3 (a b c d e f:Fin 3):
 let w:List Nat:=[a.val,b.val,c.val,d.val,e.val,f.val]
 w.count 0=2 → w.count 1=2 → w.count 2=2 → recon w=true:=by
 fin_cases a <;> revert b c d e f <;> decide
theorem all_orders (r:Nat)(w:List Nat)(h:coreType r w)(n:w.length=r+3)(b:∀i∈w,i<r):
 (r=2 ∧ w∈orders2) ∨ (r=3 ∧ ∃p∈perms,w.map (decode p)∈orders3):=by
 rcases h with ⟨rfl,h0,h1⟩|⟨rfl,h0,h1,h2⟩
 · left;refine ⟨rfl,?_⟩
   obtain ⟨a,b',c,d,e,rfl⟩:∃a b c d e,w=[a,b,c,d,e]:=by
    cases w with | nil=>simp at n | cons a l=>cases l with | nil=>simp at n | cons b l=>cases l with | nil=>simp at n | cons c l=>cases l with | nil=>simp at n | cons d l=>cases l with | nil=>simp at n | cons e l=>cases l <;> simp_all
   exact class2 ⟨a,b a (by simp)⟩ ⟨b',b b' (by simp)⟩ ⟨c,b c (by simp)⟩ ⟨d,b d (by simp)⟩ ⟨e,b e (by simp)⟩ h0 h1
 · right;refine ⟨rfl,?_⟩
   obtain ⟨a,b',c,d,e,f,rfl⟩:∃a b c d e f,w=[a,b,c,d,e,f]:=by
    cases w with | nil=>simp at n | cons a l=>cases l with | nil=>simp at n | cons b l=>cases l with | nil=>simp at n | cons c l=>cases l with | nil=>simp at n | cons d l=>cases l with | nil=>simp at n | cons e l=>cases l with | nil=>simp at n | cons f l=>cases l <;> simp_all
   have k:=class3 ⟨a,b a (by simp)⟩ ⟨b',b b' (by simp)⟩ ⟨c,b c (by simp)⟩ ⟨d,b d (by simp)⟩ ⟨e,b e (by simp)⟩ ⟨f,b f (by simp)⟩ h0 h1 h2
   simpa [recon] using k
end E3PureOrders