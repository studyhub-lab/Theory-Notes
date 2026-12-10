import PatlangInclusionDepth.Defs
namespace NonerasingMembership
open PatlangInclusionDepth
variable {α : Type} [DecidableEq α]
abbrev Env (α : Type) := Nat → Option (List α)
def Ext (h : GroundSubst α) (E : Env α) : Prop :=
  ∀ x v, E x=some v → h.toFun x=v
def Valid (E : Env α) : Prop := ∀ x v,E x=some v → v≠[]
def put (E : Env α) (x : Nat) (v : List α) : Env α :=
  fun y => if y=x then some v else E y
theorem valid_put {E : Env α} (good : Valid E) (x : Nat) {v : List α} (ne : v≠[]) :
    Valid (put E x v) := by
  intro y u hu
  by_cases eq:y=x
  · subst y; simp [put] at hu; simpa [←hu] using ne
  · exact good _ _ (by simpa [put,eq] using hu)
theorem extends_put {E : Env α} {h : GroundSubst α} (eh : Ext h E)
    {x : Nat} {v : List α} (hv : h.toFun x=v) : Ext h (put E x v) := by
  intro y u hu
  by_cases eq:y=x
  · subst y; simpa [put,hv] using hu
  · exact eh _ _ (by simpa [put,eq] using hu)
theorem extends_old {E : Env α} {h : GroundSubst α} (x : Nat) (v : List α)
    (ok : E x=none ∨ E x=some v) (eh : Ext h (put E x v)) : Ext h E := by
  intro y u hu
  by_cases eq:y=x
  · subst y
    rcases ok with a | a
    · simp [a] at hu
    · have : v=u := Option.some.inj (a.symm.trans hu)
      exact (eh _ v (by simp [put])).trans this
  · exact eh _ _ (by simpa [put,eq] using hu)

def accepts (E : Env α) : List (Sym α) → List α → Bool
  | [],w => decide (w=[])
  | Sym.const c :: p,[] => false
  | Sym.const c :: p,a::w => decide (a=c) && accepts E p w
  | Sym.var x :: p,w => (List.range (w.length+1)).any fun n =>
      decide (0<n ∧ (E x=none ∨ E x=some (w.take n))) &&
      accepts (put E x (w.take n)) p (w.drop n)

theorem extends_some [Inhabited α] (E : Env α) (good : Valid E) :
    ∃ h : GroundSubst α, Ext h E := by
  let h : GroundSubst α := {
    toFun := fun i => (E i).getD [default]
    nonempty := by
      intro i
      cases hi : E i with
      | none => simp
      | some u => simpa using good i u hi }
  exact ⟨h,fun i u hi => by simp [h,hi]⟩

/-- Complete and sound for the real non-erasing semantics, since only the positive
prefix lengths of the current target word need be tested for a new variable.
The same split also correctly enforces all occurrences of a previously bound variable. -/
theorem accepts_iff [Inhabited α] (p : List (Sym α)) (E : Env α) (good : Valid E) (w : List α) :
    accepts E p w=true ↔ ∃ h : GroundSubst α, Ext h E ∧ evalPat h p=w := by
  induction p generalizing E w with
  | nil =>
    simp only [accepts,decide_eq_true_eq, evalPat]
    constructor
    · intro hw
      obtain ⟨h,eh⟩ := extends_some E good
      exact ⟨h,eh,hw.symm⟩
    · rintro ⟨_,_,h⟩; exact h.symm
  | cons sym p ih =>
    cases sym with
    | const c =>
      cases w with
      | nil => simp [accepts,evalPat,evalSym]
      | cons a w =>
        simp only [accepts,Bool.and_eq_true,decide_eq_true_eq,evalPat,evalSym,List.singleton_append,List.cons.injEq]
        constructor
        · rintro ⟨ha,acc⟩
          obtain ⟨h,eh,hh⟩ := (ih E good w).mp acc
          exact ⟨h,eh,ha.symm,hh⟩
        · rintro ⟨h,eh,ha,hh⟩
          exact ⟨ha.symm,(ih E good w).mpr ⟨h,eh,hh⟩⟩
    | var x =>
      simp only [accepts,List.any_eq_true,List.mem_range,Bool.and_eq_true,
        decide_eq_true_eq,evalPat,evalSym]
      constructor
      · rintro ⟨n,hlen,⟨hp,ok⟩,acc⟩
        have ne : w.take n ≠ [] := by
          intro h0
          have h := congrArg List.length h0
          simp only [List.length_take,List.length_nil] at h
          omega
        obtain ⟨h,eh,hw⟩ := (ih (put E x (w.take n)) (valid_put good x ne) (w.drop n)).mp acc
        have hx := eh x (w.take n) (by simp [put])
        refine ⟨h,extends_old x _ ok eh,?_⟩
        rw [hx,hw,List.take_append_drop]
      · rintro ⟨h,eh,hw⟩
        let n := (h.toFun x).length
        have np : 0<n := by
          have hn := h.nonempty x
          cases he : h.toFun x with
          | nil => exact False.elim (hn he)
          | cons b bs => simp [n,he]
        have nl : n<w.length+1 := by rw [←hw]; simp [n]
        have tk : w.take n=h.toFun x := by rw [←hw]; simp [n]
        have dr : w.drop n=evalPat h p := by rw [←hw]; simp [n]
        have ok : E x=none ∨ E x=some (w.take n) := by
          cases eq : E x with
          | none => exact Or.inl rfl
          | some u => exact Or.inr (by rw [tk,eh x u eq])
        refine ⟨n,nl,⟨np,ok⟩,?_⟩
        rw [tk,dr]
        exact (ih _ (valid_put good x (h.nonempty x)) _).mpr ⟨h,extends_put eh rfl,rfl⟩

theorem membership_iff [Inhabited α] (p : List (Sym α)) (w : List α) :
    accepts (fun _ => none) p w=true ↔ w∈patLang α p := by
  rw [accepts_iff p _ (by intro i v h; contradiction) w]
  constructor
  · rintro ⟨h,_,hw⟩; exact ⟨h,hw⟩
  · rintro ⟨h,hw⟩; exact ⟨h,by intro i v h; contradiction,hw⟩
end NonerasingMembership
