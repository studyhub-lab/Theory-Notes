import PatternHomogeneousWindows
namespace E3TwoCellWindows
open E3HomogeneousWindows
def cut (d:Nat→Nat)(i:Nat):=min 2 (d i)
private theorem splitAt (d:Nat→Nat)(a:Nat):∀k,pos d (a+k)=pos d a+pos (fun t=>d (a+t)) k:=by
 intro k;induction k with
 | zero=>simp [pos]
 | succ k ih=>rw [Nat.add_succ,pos,ih,pos];omega
private theorem shortExact (d:Nat→Nat):∀k,pos d k≤2→pos (cut d) k=pos d k:=by
 intro k;induction k with
 | zero=>intro; rfl
 | succ k ih=>
   simp only [pos];intro le
   rw [ih (by omega)];unfold cut;omega
/-- Unlike cap 3, this is intentionally only forward; that is enough to pull
a certificate coloring back to the longer original word. -/
theorem preserved_overlap (d:Nat→Nat)(a b h k:Nat)(hh:h≤2)(hk:k≤2)
 (e:pos d a+h=pos d b+k):pos (cut d) a+h=pos (cut d) b+k:=by
 have ordered (i j u v:Nat)(le:i≤j)(hu:u≤2)(E:pos d i+u=pos d j+v):
      pos (cut d) i+u=pos (cut d) j+v:=by
   obtain ⟨s,rfl⟩:=Nat.exists_eq_add_of_le le
   rw [splitAt d] at E
   rw [splitAt (cut d)]
   have C:=shortExact (fun t=>d (i+t)) s (by omega)
   change pos (fun t=>cut d (i+t)) s=pos (fun t=>d (i+t)) s at C
   rw [C];omega
 by_cases s:a≤b
 · exact ordered _ _ _ _ s hh e
 · exact (ordered _ _ _ _ (by omega) hk e.symm).symm
theorem arbitrary_length_coloring {α:Type}(fallback:α)(N offset:Nat)(d:Nat→Nat)(C:Nat→α):
 ∃F:Nat→α,∀i<N,∀h≤2,F (offset+pos d i+h)=C (pos (cut d) i+h):=by
 classical
 let J:=Fin N × Fin 3
 let A (x:J):Nat:=offset+pos d x.1.val+x.2.val
 let B (x:J):Nat:=pos (cut d) x.1.val+x.2.val
 have well {x y:J}(e:A x=A y):B x=B y:=by
   apply preserved_overlap
   · have H:=x.2.isLt;omega
   · have H:=y.2.isLt;omega
   · dsimp [A] at e;omega
 let F (z:Nat):α:=if E:∃x:J,A x=z then C (B (Classical.choose E)) else fallback
 refine ⟨F,?_⟩
 intro i hi h hh
 let x:J:=(⟨i,hi⟩,⟨h,by omega⟩)
 have ex:∃y:J,A y=A x:=⟨x,rfl⟩
 change F (A x)=C (B x)
 simp only [F,dif_pos ex]
 exact congrArg C (well (Classical.choose_spec ex))
theorem converse_is_false :
 pos (cut (fun _=>7)) 0+2=pos (cut (fun _=>7)) 1+0 ∧
 pos (fun _=>7) 0+2≠pos (fun _=>7) 1+0:=by decide
end E3TwoCellWindows
