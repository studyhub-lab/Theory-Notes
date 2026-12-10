import PatternSingleLiteralAllLengths
namespace E3HomogeneousWindows
/-- Prefix positions in any (even unbounded and non-strict) gap sequence. -/
def pos (d : Nat → Nat) : Nat → Nat
 | 0 => 0
 | n+1 => pos d n + d n
def clip (d : Nat → Nat) (i : Nat) := min 3 (d i)
private theorem splitPos (d : Nat → Nat) (a : Nat) : ∀ n,
 pos d (a+n) = pos d a + pos (fun i => d (a+i)) n := by
 intro n; induction n with
 | zero => simp [pos]
 | succ n ih => rw [Nat.add_succ,pos,ih,pos]; omega
private theorem capped (d : Nat → Nat) : ∀ n, min 3 (pos d n) = min 3 (pos (clip d) n) := by
 intro n; induction n with
 | zero => rfl
 | succ n ih =>
   simp only [pos,clip]; omega
/-- All equality relations on windows survive clipping: this is the all-length
step; no upper bound on a gap, the number of windows or the alphabet is needed. -/
theorem window_overlap_iff (d : Nat → Nat) (a b h k : Nat) (hh:h≤2) (hk:k≤2) :
 pos d a+h=pos d b+k ↔ pos (clip d) a+h=pos (clip d) b+k := by
 have ordered (i j u v : Nat) (le:i≤j) (hu:u≤2) :
    pos d i+u=pos d j+v ↔ pos (clip d) i+u=pos (clip d) j+v := by
   obtain ⟨s,rfl⟩:=Nat.exists_eq_add_of_le le
   rw [splitPos d,splitPos (clip d)]
   have c:=capped (fun t=>d (i+t)) s
   change min 3 (pos (fun t=>d (i+t)) s)=min 3 (pos (fun t=>clip d (i+t)) s) at c
   omega
 by_cases o:a≤b
 · exact ordered _ _ _ _ o hh
 · simpa only [eq_comm] using ordered b a k h (by omega) hk
/-- Any coloring on capped windows lifts to an actual total original word-coordinate
coloring; coordinates in neither a repeated window nor its next two bits are free. -/
theorem lift_all_windows {α:Type} (fallback:α) (N offset:Nat) (d:Nat→Nat)(C:Nat→α):
 ∃ F:Nat→α, ∀i<N,∀h≤2,F (offset+pos d i+h)=C (pos (clip d) i+h) := by
 classical
 let J:=Fin N × Fin 3
 let A (x:J):Nat:=offset+pos d x.1.val+x.2.val
 let B (x:J):Nat:=pos (clip d) x.1.val+x.2.val
 have eqB {x y:J}(eq:A x=A y):B x=B y:=by
   have E:pos d x.1.val+x.2.val=pos d y.1.val+y.2.val:=by dsimp [A] at eq;omega
   exact (window_overlap_iff d _ _ _ _ (by have H:=x.2.isLt;omega) (by have H:=y.2.isLt;omega)).mp E
 let F (z:Nat):α:=if E:∃x:J,A x=z then C (B (Classical.choose E)) else fallback
 refine ⟨F,?_⟩
 intro i hi h hh
 let x:J:=(⟨i,hi⟩,⟨h,by omega⟩)
 have ex:∃y:J,A y=A x:=⟨x,rfl⟩
 change F (A x)=C (B x)
 simp only [F,dif_pos ex]
 exact congrArg C (eqB (Classical.choose_spec ex))
/-- For any two positions of the lower pattern, one of the three nonzero binary
projections of their two-bit labels agrees at those positions. -/
theorem three_projections : ∀ a b c d:Bool, a=c ∨ b=d ∨ Bool.xor a b=Bool.xor c d := by decide
end E3HomogeneousWindows
