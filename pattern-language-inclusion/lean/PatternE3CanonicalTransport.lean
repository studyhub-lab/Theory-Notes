import PatternE3ShortMatcher
import Mathlib.Data.List.Dedup
namespace E3CanonicalTransport
open PatlangInclusionDepth
def renSym {α:Type}(f:Nat→Nat):Sym α→Sym α
  | .var x=>.var (f x)
  | .const c=>.const c
def ren {α:Type}(f:Nat→Nat)(q:List (Sym α)):=q.map (renSym f)
def pull {α:Type}(f:Nat→Nat)(h:GroundSubst α):GroundSubst α:=
  ⟨fun x=>h.toFun (f x),fun x=>h.nonempty (f x)⟩
theorem eval_ren {α:Type}(f:Nat→Nat)(h:GroundSubst α)(q:List (Sym α)):
    evalPat h (ren f q)=evalPat (pull f h) q:=by
  induction q with
  | nil=>rfl
  | cons a q ih=> cases a <;> simp [ren,renSym,evalPat,evalSym,pull] at ih ⊢ <;> exact ih
theorem lang_ren {α:Type}(q:List (Sym α))(f g:Nat→Nat)(inv:∀ x∈patVars q,g (f x)=x):
    patLang α (ren f q)=patLang α q:=by
  ext w;constructor
  · rintro ⟨h,rfl⟩;exact ⟨pull f h,(eval_ren f h q).symm⟩
  · rintro ⟨h,rfl⟩;refine ⟨pull g h,?_⟩;rw [eval_ren]
    apply evalPat_congr_on_vars;intro x m;change h.toFun (g (f x))=h.toFun x;rw [inv x m]
theorem vars_ren {α:Type}(f:Nat→Nat)(q:List (Sym α)):patVars (ren f q)=(patVars q).image f:=by
  induction q with
  | nil=>simp [ren,patVars]
  | cons a q ih=>simp only [ren] at ih;cases a <;> simp [ren,renSym,patVars,Finset.image_insert,ih]
theorem transport (q:List (Sym Bool))(f g:Nat→Nat)(inv:∀x∈patVars q,g (f x)=x):
    E3AllLengths.bound (ren f q) ↔ E3AllLengths.bound q:=by
  have card:((patVars q).image f).card=(patVars q).card:=Finset.card_image_of_injOn (by
    intro x hx y hy e;exact (inv x hx).symm.trans ((congrArg g e).trans (inv y hy)))
  have len:(ren f q).length=q.length:=by simp [ren]
  unfold E3AllLengths.bound PatternCompressionAudit.twoStepSlice
  rw [len,vars_ren,card,lang_ren q f g inv]
def names {α:Type}(q:List (Sym α)):List Nat:=q.filterMap (fun s=> match s with | .var x=>some x | .const _=>none)
theorem mem_names {α:Type}(x:Nat)(q:List (Sym α)):x∈names q ↔ x∈patVars q:=by
  induction q with | nil=>simp [names,patVars] | cons a q ih=>cases a <;> simp [names,patVars] at ih ⊢ <;> simp [ih]
def repetitions {α:Type}(q:List (Sym α)):List Nat:=((names q).filter (fun x=>2≤(names q).count x)).reverse.dedup.reverse
def label (q:List (Sym Bool))(x:Nat):Nat:=
  if 2≤(names q).count x then 2*(repetitions q).idxOf x else 2*q.idxOf (.var x)+1
def inverse (q:List (Sym Bool))(u:Nat):Nat:=
  if u%2=0 then ((repetitions q)[u/2]?).getD 0 else
    match q[u/2]? with | some (.var x)=>x | _=>0
theorem var_mem {α:Type}(q:List (Sym α))(x:Nat):Sym.var x∈q ↔ x∈patVars q:=by
  induction q with | nil=>simp [patVars] | cons a q ih=>cases a <;> simp [patVars,ih]
theorem left_inverse (q:List (Sym Bool))(x:Nat)(m:x∈patVars q):inverse q (label q x)=x:=by
  by_cases cnt:2≤(names q).count x
  · have inR:x∈repetitions q:=by simp [repetitions,(mem_names x q).2 m,cnt]
    simp [inverse,label,cnt,List.getElem?_idxOf inR]
  · have inQ:Sym.var x∈q:=(var_mem q x).mpr m
    simp [inverse,label,cnt,List.getElem?_idxOf inQ,Nat.add_div]
def canonical (q:List (Sym Bool)):=ren (label q) q
theorem original (q:List (Sym Bool)):E3AllLengths.bound (canonical q) ↔ E3AllLengths.bound q:=
  transport q (label q) (inverse q) (left_inverse q)
theorem arbitrary_of_receipts
    (covered:∀q:List (Sym Bool),excess q=3→HasNoThreeAdjSingletons q→q.length≤20→
      ∃ a rows masks,E3ShortMatcher.TestFast (canonical q) a rows masks=true)
    (q:List (Sym Bool))(he:excess q=3):E3AllLengths.bound q:=by
  apply E3AllLengths.lift _ q he
  intro p hp hc hb
  obtain ⟨a,rows,masks,ok⟩:=covered p hp hc hb
  apply (original p).mp
  have cv:((patVars p).image (label p)).card=(patVars p).card:=Finset.card_image_of_injOn (by
    intro x hx y hy e
    exact (left_inverse p x hx).symm.trans ((congrArg (inverse p) e).trans (left_inverse p y hy)))
  have same:excess (canonical p)=3:=by
    unfold excess canonical;rw [vars_ren,cv];simpa [ren] using hp
  exact E3ShortMatcher.proven _ same a rows masks ok
end E3CanonicalTransport
