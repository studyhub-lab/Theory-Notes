import PatternE3OriginalRuns
import PatternE3GapTransport
namespace E3FourOccurrences
open PatlangInclusionDepth E3OriginalRuns E3GapTransport
abbrev cap (s : List Nat) := s.take 2
theorem clip_all (x:Nat)(pre:List Nat)(ss:List (List Nat))
    (nd:(x::ss.flatten).Nodup)(sep:∀j∈ss.flatten,j∉pre):
    E3AllLengths.bound (sy (pre++gaps x ss)) ↔ E3AllLengths.bound (sy (pre++gaps x (ss.map cap))):=by
  match ss with
  | []=>rfl
  | [s]=>
    have ds:s.Nodup:=by simpa using (List.nodup_cons.mp nd).2
    have er:=clip (sy pre) [] s ds (by
      intro j mj;constructor
      · rw [mem_sy];exact sep j (by simpa using mj)
      · simp [patVars])
    simpa [gaps,sy,cap] using er
  | s::t::tt=>
    let u:=t::tt
    have N:(x::(s++u.flatten)).Nodup:=by simpa [u] using nd
    have nx:= (List.nodup_cons.mp N).1
    obtain ⟨ds,du,dis⟩:=List.nodup_append.mp (List.nodup_cons.mp N).2
    have D: (x::u.flatten).Nodup:=List.nodup_cons.mpr ⟨fun h=>nx (List.mem_append_right _ h),du⟩
    have mc:∀j∈cap s,j∈s:=fun _ m=>(List.take_sublist 2 s).subset m
    have e:=clip (sy pre) (sy (x::gaps x u)) s ds (by
      intro j mj;rw [mem_sy,mem_sy]
      constructor
      · apply sep;simp [mj]
      · intro h
        have h2:j∈x::u.flatten:=by
          rcases List.mem_cons.mp h with k|k
          · simp [k]
          · exact mem_gap x j u k
        rcases List.mem_cons.mp h2 with rfl|hv
        · exact nx (List.mem_append_left _ mj)
        · exact dis j mj j hv rfl)
    have recu:=clip_all x (pre++cap s++[x]) u D (by
      intro j mj
      have jp:j∉pre:=sep j (by simp [u] at mj;simp [mj,u] <;> tauto)
      have js:j∉cap s:=fun h=>dis j (mc j h) j mj rfl
      have jx:j≠x:=by rintro rfl;exact nx (List.mem_append_right _ mj)
      simp [jp,js,jx])
    change E3AllLengths.bound (sy (pre++((s++[x])++gaps x u))) ↔
      E3AllLengths.bound (sy (pre++((cap s++[x])++gaps x (u.map cap))))
    have first:E3AllLengths.bound (sy (pre++((s++[x])++gaps x u))) ↔
      E3AllLengths.bound (sy (pre++((cap s++[x])++gaps x u))):=by
      simpa [sy,cap,List.append_assoc] using e
    exact first.trans (by simpa [List.append_assoc] using recu)
termination_by ss.length

def g (z:Nat)(a:Fin 3):List Nat:=if a=2 then [z,z+1] else if a=1 then [z] else []
def g0 (a:Fin 3):List Nat:=if a=2 then [100,101] else if a=1 then [101] else []
def C (a i j k b:Fin 3):List (List Nat):=[g0 a,g 2 i,g 4 j,g 6 k,g 102 b]
theorem size_g (z:Nat)(a:Fin 3):(g z a).length=a.val:=by fin_cases a <;> rfl
theorem size_g0(a:Fin 3):(g0 a).length=a.val:=by fin_cases a <;> decide
set_option maxRecDepth 30000
set_option maxHeartbeats 10000000
theorem base (a i j k b:Fin 3):E3AllLengths.bound (sy (gaps 0 (C a i j k b))):=by
  have original:=E3FourCopies.all_five_gaps a b i j k
  have heq:sy (gaps 0 (C a i j k b))=E3FourCopies.L a (E3FourCopies.R b (E3FourCopies.inner i j k)):=by
    fin_cases a <;> fin_cases i <;> fin_cases j <;> fin_cases k <;> fin_cases b <;> rfl
  rwa [heq]
theorem nodup_c (a i j k b:Fin 3):(0::(C a i j k b).flatten).Nodup:=by
  fin_cases a <;> fin_cases i <;> fin_cases j <;> fin_cases k <;> fin_cases b <;> decide
def bounded (s:List Nat):Fin 3:=⟨(cap s).length,by change (s.take 2).length<3;have h:=List.length_take_le 2 s;omega⟩
theorem subflatten (u:List (List Nat)): (u.map cap).flatten.Sublist u.flatten:=by
  induction u with
  | nil=>simp
  | cons h t ih=>simp only [List.map_cons,List.flatten_cons];exact (List.take_sublist 2 h).append ih

/-- Any four positions of one repeated variable, separated and flanked by
arbitrary lists of mutually fresh singleton names; neither gap lengths nor names are bounded.
The conclusion is about the original, nonerasing binary language, not a proxy word. -/
theorem raw_four (x:Nat)(a i j k b:List Nat)(nd:(x::[a,i,j,k,b].flatten).Nodup):
    E3AllLengths.bound (sy (gaps x [a,i,j,k,b])):=by
  let gs:=[a,i,j,k,b]
  let cc:=C (bounded a) (bounded i) (bounded j) (bounded k) (bounded b)
  have D:(x::(gs.map cap).flatten).Nodup:=nd.sublist ((subflatten gs).cons₂ x)
  have ren:=alpha 0 x cc (gs.map cap) (nodup_c _ _ _ _ _) D (by simp [cc,C,gs,size_g0,size_g,bounded])
  have r:=ren.mp (base _ _ _ _ _)
  have original:=clip_all x [] gs nd (by simp)
  exact original.mpr r
end E3FourOccurrences
