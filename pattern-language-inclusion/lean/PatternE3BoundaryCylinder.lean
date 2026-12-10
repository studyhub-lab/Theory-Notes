import PatternE3CanonicalTransport
namespace E3BoundaryCylinder
open PatlangInclusionDepth
def introduce (h:GroundSubst Bool) (x:Nat) (b:Bool) : GroundSubst Bool where
  toFun i := if i=x then [b] else h.toFun i
  nonempty i := by by_cases e:i=x <;> simp [e,h.nonempty]
theorem left_mem (q:List (Sym Bool)) (x:Nat) (fresh:x∉patVars q)
    (b:Bool) (w:List Bool)(hw:w∈patLang Bool q):
    b::w ∈ patLang Bool (.var x::q):=by
  obtain ⟨h,rfl⟩:=hw
  refine ⟨introduce h x b,?_⟩
  have eq:evalPat (introduce h x b) q=evalPat h q:=by
    apply evalPat_congr_on_vars;intro i hi;have e:i≠x:=by rintro rfl;exact fresh hi
    simp [introduce,e]
  change (introduce h x b).toFun x ++ evalPat (introduce h x b) q = _
  rw [eq];simp [introduce]
def left (p:Bool×List Bool):List Bool:=p.1::p.2
def cylinder (A:Finset (List Bool)) : Finset (List Bool):=((Finset.univ:Finset Bool) ×ˢ A).image left
theorem cylinder_card (A:Finset (List Bool)) : (cylinder A).card=2*A.card:=by
  unfold cylinder
  rw [Finset.card_image_of_injOn]
  · simp
  · rintro ⟨x,u⟩ _ ⟨y,v⟩ _ e
    simpa [left] using e
theorem cyl_mem {A:Finset (List Bool)} {z:List Bool} :
    z∈cylinder A ↔ ∃b t,t∈A ∧ z=b::t:=by
  simp only [cylinder, Finset.mem_image, Finset.mem_product, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨⟨b,t⟩,m,rfl⟩;exact ⟨b,t,m,rfl⟩
  · rintro ⟨b,t,m,rfl⟩;exact ⟨⟨b,t⟩,m,rfl⟩
theorem cylinder_closed {A:Finset (List Bool)} (cl:IsXor3Closed A):IsXor3Closed (cylinder A):=by
  intro x mx y my z mz
  obtain ⟨a,s,ms,rfl⟩:=cyl_mem.mp mx
  obtain ⟨b,t,mt,rfl⟩:=cyl_mem.mp my
  obtain ⟨c,u,mu,rfl⟩:=cyl_mem.mp mz
  exact cyl_mem.mpr ⟨_,_,cl s ms t mt u mu,rfl⟩
/-- A certificate at the longer, fresh-variable-extended actual pattern certifies the shorter
original. No restrictions on the rest of the pattern or its finite slices. -/
theorem erase_fresh_left (q:List (Sym Bool)) (x:Nat) (fresh:x∉patVars q)
    (h:E3AllLengths.bound (.var x::q)):E3AllLengths.bound q:=by
  refine ⟨fun w m=>m.2,?_⟩
  intro A sub cl
  have ext:∀w∈cylinder A,w∈PatternCompressionAudit.twoStepSlice Bool (.var x::q):=by
    intro w hw;obtain ⟨b,t,mt,rfl⟩:=cyl_mem.mp hw
    exact ⟨left_mem q x fresh b t (sub t mt).1,by have e:=(sub t mt).2;simp;omega⟩
  have R:=h.2 _ ext (cylinder_closed cl)
  rw [cylinder_card] at R
  have l:(patVars (Sym.var x::q)).card=(patVars q).card+1:=by simp [patVars,fresh]
  rw [l,show (patVars q).card+1+3=(patVars q).card+3+1 by omega,pow_succ] at R
  omega
end E3BoundaryCylinder