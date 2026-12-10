import PatternE3GapWeave
import PatternE3AnyMarkedSkeleton
namespace E3GapWeave
open PatlangInclusionDepth E3OriginalRuns E3AnyMarkedSkeleton
theorem zip_tail (ks:List S)(ss:List (List Nat))(len:ks.length=ss.length):
 tail (ks.zip ss)=weave ks ss:=by
 induction ks generalizing ss with
 | nil=>cases ss <;> simp_all [tail,weave]
 | cons a ks ih=>cases ss with
   | nil=>simp at len
   | cons u us=>simp only [List.length_cons,Nat.succ.injEq] at len;simp [tail,weave,ih us len]
theorem zip_keys (ks:List S)(ss:List (List Nat))(len:ks.length=ss.length):keys (ks.zip ss)=ks:=by
 induction ks generalizing ss with
 | nil=>rfl
 | cons a ks ih=>cases ss with
   | nil=>simp at len
   | cons u us=>simp only [List.length_cons,Nat.succ.injEq] at len;simpa [keys] using congrArg (List.cons a) (ih us len)
theorem zip_pool (ks:List S)(ss:List (List Nat))(len:ks.length=ss.length):pool (ks.zip ss)=ss.flatten:=by
 induction ks generalizing ss with
 | nil=>cases ss <;> simp_all [pool]
 | cons a ks ih=>cases ss with
   | nil=>simp at len
   | cons u us=>simp only [List.length_cons,Nat.succ.injEq] at len;simpa [pool] using congrArg (List.append u) (ih us len)
theorem zip_cut (ks:List S)(ss:List (List Nat)):cut (ks.zip ss)=ks.zip (ss.map (List.take 2)):=by
 induction ks generalizing ss with
 | nil=>rfl
 | cons a ks ih=>cases ss with
   | nil=>rfl
   | cons u us=>simpa [cut] using congrArg (List.cons (a,u.take 2)) (ih us)
/-- Trimming all six original runs (or any number) is an equivalence. The gap containing
a constant cannot itself be treated as an erasable singleton, since constants stay in ks. -/
theorem trim (ks:List S)(ss:List (List Nat))(len:ss.length=ks.length+1)
  (fresh:ss.flatten.Nodup)(sep:∀j∈ss.flatten,j∉patVars ks):
  E3AllLengths.bound (around ks ss) ↔ E3AllLengths.bound (around ks (ss.map (List.take 2))):=by
 cases ss with
 | nil=>simp at len
 | cons u us=>
   have h:ks.length=us.length:=by simpa using len.symm
   have h':ks.length=(us.map (List.take 2)).length:=by simpa using h
   have a:=@marked_runs ([]:List S) u (ks.zip us)
   have nd:(u++pool (ks.zip us)).Nodup:=by simpa [zip_pool ks us h] using fresh
   have sep':∀j∈u++pool (ks.zip us),j∉patVars ([]:List S) ∧ j∉patVars (keys (ks.zip us)):=by
     intro j hj;refine ⟨by simp [patVars],?_⟩
     rw [zip_keys ks us h];apply sep j;simpa [zip_pool ks us h] using hj
   have ender:=a nd sep'
   simpa [around,zip_tail ks us h,zip_cut,zip_tail ks _ h'] using ender
end E3GapWeave
