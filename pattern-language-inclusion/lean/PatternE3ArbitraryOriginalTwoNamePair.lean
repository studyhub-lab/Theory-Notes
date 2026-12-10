import PatternE3PureReceiptBankTransfer
import PatternE3Pure2331OriginalCoverage
namespace E3PairScientific
open PatlangInclusionDepth E3GapWeave E3OriginalRuns E3PureOrbit E3PureRuns E3PureOrders E3ExactManifest
def Row (i:Nat) :Prop:=∀batch∈batches 2 i,∀g∈batch,
 E3AllLengths.bound (saturated 2 (keyAt orders2 i) (digits 4 g))
theorem retained (i g:Nat)(hi:i<10)(hg:g<81)(k:keep 4 reflect2 i g=true)(h:Row i):
 E3AllLengths.bound (saturated 2 (keyAt orders2 i) (digits 4 g)):=by
 by_cases old:prior 2 i g=true
 · exact prior2 i g hi old
 · have D:g∈tailKeys 2 4 reflect2 i:=List.mem_filter.mpr ⟨List.mem_range.mpr hg,by simp [k,old]⟩
   rw [table2 ⟨i,hi⟩] at D
   obtain ⟨b,bm,gm⟩:=List.mem_flatten.mp D
   exact h b bm g gm
theorem any_digits (i g:Nat)(hi:i<10)(hg:g<81)(h:Row i)(v:Row (mir reflect2 i)):
 E3AllLengths.bound (saturated 2 (keyAt orders2 i) (digits 4 g)):=by
 by_cases k:keep 4 reflect2 i g=true
 · exact retained i g hi hg k h
 · have z:=all_links_2 i hi g hg
   simp only [linkTest,if_neg k,Bool.and_eq_true,decide_eq_true_eq] at z
   exact reversal_key _ _ _ _ _ z.2 (retained _ _ z.1.1.1 z.1.1.2 z.1.2 v)
theorem shell (i:Nat)(hi:i<10)(h:Row i)(v:Row (mir reflect2 i))(x y:Nat)(xy:x≠y)
 (word:List Nat)(wmem:∀a∈word,a∈[x,y])(order:word.map ([x,y]:List Nat).idxOf = keyAt orders2 i)
 (first last:List Nat)(ss:List (List Nat))(interior:ss.length=4)
 (fresh:([x,y]++(first::(ss++[last])).flatten).Nodup):
 E3AllLengths.bound (around (sy word) (first::(ss++[last]))):=by
 have km:=key_mem orders2 i hi
 have ll: (keyAt orders2 i).length=5:=all_words_valid.1 _ km
 have wl:word.length=5:=by simpa using (congrArg List.length order).trans ll
 have wp:∀a∈keyAt orders2 i,a<2:=by
   rw [←order];intro a ha
   obtain ⟨b,bm,rfl⟩:=List.mem_map.mp ha
   exact List.idxOf_lt_length_iff.mpr (wmem b bm)
 let mid:=ss.map (fun z=>min 2 z.length)
 have ml:mid.length=4:=by simpa [mid] using interior
 have mb:∀j∈mid,j≤2:=by intro j hj;obtain ⟨l,_,rfl⟩:=List.mem_map.mp hj;omega
 have capSum : ∀(l:List Nat),(∀j∈l,j≤2)→l.sum≤2*l.length:=by
   intro l;induction l with
   | nil=>simp
   | cons a l ih=>intro b;have aa:=b a (by simp);have bb:=ih (fun z hz=>b z (List.mem_cons_of_mem _ hz));simp;omega
 have small:2+mid.sum≤100:=by have q:=capSum mid mb;omega
 have gm:=encode_lt mid mb
 have gd:digits 4 (encode mid)=mid:=by rw [←ml];exact digits_of_encode mid mb
 have S:=any_digits i (encode mid) hi (by simpa [ml] using gm) h v
 rw [gd] at S
 have lift:=from_saturated 2 (keyAt orders2 i) mid
   (⟨min 2 first.length,by omega⟩:Fin 3) (⟨min 2 last.length,by omega⟩:Fin 3)
   (by omega) wp mb small S
 apply (original_to_profile [x,y] word (first::(ss++[last])) wmem (by simp [interior,wl]) fresh).mpr
 simpa [order,mid] using lift
end E3PairScientific
