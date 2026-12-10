import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.AffineSpace.AffineSubspace.Defs
import Mathlib.LinearAlgebra.Dimension.Constructions

namespace N12Quotient
noncomputable section

/-- A nonempty codimension-d affine flat is precisely a fiber of a
surjective d-coordinate linear map; no assumption on the coordinates of its point. -/
theorem exact_syndrome_fiber {K V : Type*} [Field K] [AddCommGroup V]
    [Module K V] [FiniteDimensional K V] (A : AffineSubspace K V)
    (v : V) (hv : v ∈ A) (d : Nat) (hd : Module.finrank K (V ⧸ A.direction) = d) :
    ∃ H : V →ₗ[K] (Fin d → K), Function.Surjective H ∧
        (∀ w : V, w ∈ A ↔ H w = H v) := by
  classical
  let e : (V ⧸ A.direction) ≃ₗ[K] (Fin d → K) := LinearEquiv.ofFinrankEq _ _ (by simpa using hd)
  let H := e.toLinearMap.comp A.direction.mkQ
  refine ⟨H,e.surjective.comp A.direction.mkQ_surjective,?_⟩
  intro w
  change w ∈ A ↔ e (A.direction.mkQ w) = e (A.direction.mkQ v)
  rw [e.injective.eq_iff,Submodule.mkQ_apply,Submodule.mkQ_apply,Submodule.Quotient.eq]
  have h := AffineSubspace.vadd_mem_iff_mem_direction (s:=A) (w-v) hv
  simpa using h

/-- Partitioning candidates by the two-bit syndrome cannot miss a flat that avoids
the zero and coordinate-unit tails: the syndrome is nonzero and no column equals it. -/
theorem avoids_zero_and_test_vectors {K V J : Type*} [Field K] [AddCommGroup V]
    [Module K V] [FiniteDimensional K V] (A : AffineSubspace K V)
    (v : V) (hv : v ∈ A) (hd : Module.finrank K (V ⧸ A.direction) = 2)
    (units : J → V) (hzero : (0:V) ∉ A) (hunit : ∀ j, units j ∉ A) :
    ∃ (H : V →ₗ[K] (Fin 2 → K)) (s : Fin 2 → K),
       Function.Surjective H ∧ s ≠ 0 ∧ (∀ j,H (units j) ≠ s) ∧ (∀ w, w ∈ A ↔ H w = s) := by
  obtain ⟨H,hsur,h⟩ := exact_syndrome_fiber A v hv 2 hd
  refine ⟨H,H v,hsur,?_,?_,h⟩
  · intro he
    exact hzero ((h 0).mpr (by rw [map_zero,he]))
  · intro j he
    exact hunit j ((h _).mpr he)
end
end N12Quotient
