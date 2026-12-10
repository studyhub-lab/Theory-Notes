import PatternE3AffineReceipt
namespace E3ShortMatcher
open PatlangInclusionDepth NonerasingMembership
variable {α:Type} [DecidableEq α]
def fast (E : Env α) : List (Sym α) → List α → Bool
  | [],w => decide (w=[])
  | Sym.const c :: p,[] => false
  | Sym.const c :: p,a::w => decide (a=c) && fast E p w
  | Sym.var x :: p,w => (List.range (w.length+1-p.length)).any fun n =>
      decide (0<n ∧ (E x=none ∨ E x=some (w.take n))) &&
      fast (put E x (w.take n)) p (w.drop n)

theorem fast_iff [Inhabited α] (p : List (Sym α)) (E : Env α) (good : Valid E) (w : List α) :
    fast E p w=true ↔ ∃ h : GroundSubst α, Ext h E ∧ evalPat h p=w := by
  induction p generalizing E w with
  | nil =>
    simp only [fast,decide_eq_true_eq, evalPat]
    constructor
    · intro hw
      obtain ⟨h,eh⟩ := extends_some E good
      exact ⟨h,eh,hw.symm⟩
    · rintro ⟨_,_,h⟩; exact h.symm
  | cons sym p ih =>
    cases sym with
    | const c =>
      cases w with
      | nil => simp [fast,evalPat,evalSym]
      | cons a w =>
        simp only [fast,Bool.and_eq_true,decide_eq_true_eq,evalPat,evalSym,List.singleton_append,List.cons.injEq]
        constructor
        · rintro ⟨ha,acc⟩
          obtain ⟨h,eh,hh⟩ := (ih E good w).mp acc
          exact ⟨h,eh,ha.symm,hh⟩
        · rintro ⟨h,eh,ha,hh⟩
          exact ⟨ha.symm,(ih E good w).mpr ⟨h,eh,hh⟩⟩
    | var x =>
      simp only [fast,List.any_eq_true,List.mem_range,Bool.and_eq_true,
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
        have bounded:n<w.length+1-p.length:=by
          have lt:=evalPat_length_ge h p
          rw [←hw,List.length_append];change (h.toFun x).length < _;omega
        have tk : w.take n=h.toFun x := by rw [←hw]; simp [n]
        have dr : w.drop n=evalPat h p := by rw [←hw]; simp [n]
        have ok : E x=none ∨ E x=some (w.take n) := by
          cases eq : E x with
          | none => exact Or.inl rfl
          | some u => exact Or.inr (by rw [tk,eh x u eq])
        refine ⟨n,bounded,⟨np,ok⟩,?_⟩
        rw [tk,dr]
        exact (ih _ (valid_put good x (h.nonempty x)) _).mpr ⟨h,extends_put eh rfl,rfl⟩

theorem membership_iff [Inhabited α] (p : List (Sym α)) (w : List α) :
    fast (fun _ => none) p w=true ↔ w∈patLang α p := by
  rw [fast_iff p _ (by intro i v h; contradiction) w]
  constructor
  · rintro ⟨h,_,hw⟩; exact ⟨h,hw⟩
  · rintro ⟨h,hw⟩; exact ⟨h,by intro i v h; contradiction,hw⟩

def TestFast (q:List (Sym Bool))(a:Nat)(rows masks:List Nat):Bool:=
  let n:=q.length+2
  (a::rows).all (fun w=> !fast (fun _=>none) q (E3AffineReceipt.word n w)) &&
  (List.range n).all (fun i=>E3AffineReceipt.assemble (rows.map (fun u=>u^^^a)) (masks[i]?.getD 0)==2^i)
theorem same (q:List (Sym Bool))(a:Nat)(rows masks:List Nat):TestFast q a rows masks=E3AffineReceipt.Test q a rows masks:=by
  have e:(fun w:Nat=>fast (fun _=>none) q (E3AffineReceipt.word (q.length+2) w))=
      (fun w:Nat=>NonerasingMembership.accepts (fun _=>none) q (E3AffineReceipt.word (q.length+2) w)):=by
    funext w; apply Bool.eq_iff_iff.mpr; rw [E3ShortMatcher.membership_iff,NonerasingMembership.membership_iff]
  have f:(fun w:Nat=> !fast (fun _=>none) q (E3AffineReceipt.word (q.length+2) w))=
      (fun w:Nat=> !NonerasingMembership.accepts (fun _=>none) q (E3AffineReceipt.word (q.length+2) w)):=by
    funext w;exact congrArg Bool.not (congrFun e w)
  simp only [TestFast,E3AffineReceipt.Test,f]
theorem proven (q:List (Sym Bool))(he:excess q=3)(a:Nat)(rows masks:List Nat)
    (ok:TestFast q a rows masks=true):E3AllLengths.bound q:=
  E3AffineReceipt.tested_e3 q he a rows masks ((same q a rows masks).symm.trans ok)
end E3ShortMatcher
