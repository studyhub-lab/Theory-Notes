import PatternE3MarkedParse
import PatternLiteralProjection
namespace E3OneLiteralOriginal
open PatlangInclusionDepth E3MarkedRuns E3MarkedParse E3CanonicalTransport E3OriginalRuns E3FourOccurrences
def mk (b:Bool)(p:Fin 4)(w y z t:List Nat):Pairs:=
  [(atPos b p 0,w),(atPos b p 1,y),(atPos b p 2,z),(atPos b p 3,t)]
theorem tag_eq (x:Nat)(b:Bool)(p j:Fin 4): tok x (atPos b p j)=E3OneLiteral.mark x b p j:=by
  by_cases e:j=p <;> simp [tok,atPos,E3OneLiteral.mark,e]
theorem sg (z:Nat)(i:Fin 3):sy (g z i)=E3FourCopies.gap z i:=by fin_cases i <;> rfl
abbrev Certificate:Prop:=∀ (p:Fin 4)(b:Bool)(a z i j k:Fin 3), E3AllLengths.bound (E3FourCopies.L a (E3FourCopies.R z (E3OneLiteral.inner p b i j k)))
theorem canonical (H:Certificate)(p:Fin 4)(b:Bool)(a i j k z:Fin 3):
    E3AllLengths.bound (sy (g0 a) ++tail 0 (mk b p (g 2 i) (g 4 j) (g 6 k) (g 102 z))):=by
  have hx:=H p b a z i j k
  have ident:sy (g0 a) ++tail 0 (mk b p (g 2 i) (g 4 j) (g 6 k) (g 102 z)) =
      E3FourCopies.L a (E3FourCopies.R z (E3OneLiteral.inner p b i j k)):=by
    fin_cases a <;> fin_cases z <;> simp only [tail,mk,tag_eq,sg,E3OneLiteral.inner] <;>
      simp [g0,E3FourCopies.L,E3FourCopies.R,E3FourCopies.gap,sy,List.append_assoc,g]
  rwa [ident]
theorem raw (H:Certificate)(x:Nat)(p:Fin 4)(b:Bool)(u v w y z:List Nat)
    (nd:(x::[u,v,w,y,z].flatten).Nodup):
    E3AllLengths.bound (sy u ++tail x (mk b p v w y z)):=by
  have nu:(x::(u++pool (mk b p v w y z))).Nodup:=by simpa [pool,mk] using nd
  have clipped:=clipMarked x [] u (mk b p v w y z) nu (by simp [patVars])
  simp only [List.nil_append] at clipped
  apply clipped.mpr
  have nn:(x::((cap u)++pool (cut (mk b p v w y z)))).Nodup:=by
    have h:=nd.sublist ((subflatten [u,v,w,y,z]).cons₂ x)
    simpa [pool,mk,cut] using h
  let A:=bounded u;let I:=bounded v;let J:=bounded w;let K:=bounded y;let Z:=bounded z
  have nc:(0::(g0 A++pool (mk b p (g 2 I) (g 4 J) (g 6 K) (g 102 Z)))).Nodup:=by
    simpa [pool,mk,C] using nodup_c A I J K Z
  apply (E3MarkedRuns.alpha 0 x _ _ _ _ nc nn (by rfl)
    (by simp [sizes,mk,cut,size_g,A,I,J,K,Z,bounded]) (by simp [size_g0,A,bounded])).mp
  exact canonical H p b A I J K Z
theorem tokens_length (q:List (Sym Bool)):q.length=(names q).length+(LiteralProjectionBoundary.literals q).length:=by
  induction q with
  | nil=>rfl
  | cons a t ih=>cases a <;> simp [names,LiteralProjectionBoundary.literals] at ih ⊢ <;> omega
/-- The source is an arbitrary original pattern; its literal projection has length exactly one
and the given actual variable occurs exactly three times. No normalization is assumed. -/
theorem all_original_of (H:Certificate)(q:List (Sym Bool))(x:Nat)(ex:excess q=3)(literal:(LiteralProjectionBoundary.literals q).length=1)
    (rep:q.count (.var x)=3):E3AllLengths.bound q:=by
  have lit:q.length=(names q).length+1:=by rw [tokens_length q,literal]
  obtain ⟨u,ps,E⟩:∃u ps,parse x q=(u,ps):=⟨_,_,Prod.eta _ |>.symm⟩
  have P:=parse_spec x q
  simp only [E] at P
  rcases P with ⟨text,clean,ct,lg⟩
  have len:(keys ps).length=4:=by omega
  obtain ⟨b,p,form⟩:=four_tags _ len (ct.trans rep)
  have d:ps.length=4:=by simpa [keys] using len
  obtain ⟨r,s,t,v,rfl⟩:∃r s t v,ps=[r,s,t,v]:=by
    cases ps with | nil=>simp at d | cons r l=>
      cases l with | nil=>simp at d | cons s l=>
        cases l with | nil=>simp at d | cons t l=>
          cases l with | nil=>simp at d | cons v l=>
            cases l <;> simp_all
  obtain ⟨a1,u1⟩:=r;obtain ⟨a2,u2⟩:=s;obtain ⟨a3,u3⟩:=t;obtain ⟨a4,u4⟩:=v
  simp [keys] at form
  rcases form with ⟨rfl,rfl,rfl,rfl⟩
  have nd:(x::(u++pool (mk b p u1 u2 u3 u4))).Nodup:=by
    rw [show u++pool (mk b p u1 u2 u3 u4)=(names q).filter (· !=x) from clean]
    exact fresh q x ex rep lit
  rw [←text]
  apply raw H;simpa [mk,pool] using nd
end E3OneLiteralOriginal
