module

public import HodgeLean.Foundations.Program.RelativeTorusProjectionProofs

@[expose] public section

/-! # Relative lattice quotients with proper projection

The first implication gives a holomorphic filtration from a finite family of holomorphic
generators on a constant lattice. The second gives properness of the projection from a
weight-one filtration. The two statements
concern the analytic torus family. Relative projectivity and cycle coverage are later steps.
-/

noncomputable section

open Manifold
open scoped TensorProduct ContDiff

namespace HodgeLean.Foundations.Program

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
variable {B : Type*} [TopologicalSpace B] [ChartedSpace E B]

/-- Global holomorphic generators give the local generators of a filtration on the constant lattice.
Source: Griffiths, Publ. Math. IHES 38 (1970), §2, (2.4) (holomorphic filtrations in flat coordinates). -/
theorem b2_const_span_isHolomorphicSubbundle
    (Λ : Type) [AddCommGroup Λ] [Module.Free ℤ Λ] [Module.Finite ℤ Λ]
    {ι : Type*} [Fintype ι] (s : ι → B → ℂ ⊗[ℤ] Λ)
    (hs : ∀ i, b2_IsHolomorphicOn E (s i) Set.univ) :
    (b2_constLocalSystem B Λ).IsHolomorphicSubbundle E
      (fun b ↦ Submodule.span ℂ (Set.range fun i ↦ s i b)) :=
  b2_const_span_isHolomorphicSubbundle_aux Λ s hs

example
    (Λ : Type) [AddCommGroup Λ] [Module.Free ℤ Λ] [Module.Finite ℤ Λ]
    {ι : Type*} [Fintype ι] (s : ι → B → ℂ ⊗[ℤ] Λ)
    (hs : ∀ i, b2_IsHolomorphicOn E (s i) Set.univ) :
    (b2_constLocalSystem B Λ).IsHolomorphicSubbundle E
      (fun b ↦ Submodule.span ℂ (Set.range fun i ↦ s i b)) :=
  b2_const_span_isHolomorphicSubbundle Λ s hs

include E in
/-- The projection from the relative lattice quotient of a weight-one filtration is proper.
Source: Griffiths, Publ. Math. IHES 38 (1970), §7(c) (families of intermediate Jacobians).
Birkenhake–Lange, Complex Abelian Varieties, 2nd ed., §1.1 (compact fundamental domain).
Mathlib: `isClosedMap_fst_of_compactSpace` and `isProperMap_iff_isClosedMap_and_compact_fibers`. -/
theorem b2_proj_isProperMap
    (L : b2_LatticeLocalSystem B) (F : ∀ b, Submodule ℂ (L.cFiber b))
    (hw : ∀ b, b2_IsWeightOne (L.fiber b) (F b)) :
    IsProperMap (b2_proj L F) :=
  b2_proj_isProperMap_aux (E := E) L F hw

include E in
example (L : b2_LatticeLocalSystem B) (F : ∀ b, Submodule ℂ (L.cFiber b))
    (hw : ∀ b, b2_IsWeightOne (L.fiber b) (F b)) :
    IsProperMap (b2_proj L F) :=
  b2_proj_isProperMap (E := E) L F hw

end HodgeLean.Foundations.Program
