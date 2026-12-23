module

public import HodgeLean.Papers.WeilIsogenyInterfaces

@[expose] public section


/-! # G32 Theorem A, the transfer layer: proofs -/

noncomputable section

open CategoryTheory AlgebraicGeometry AlgebraicGeometry.ComplexPoint TopologicalSpace Set
open scoped CategoryTheory.MonObj Manifold ContDiff
open HodgeLean.RealDefs HodgeLean.Foundations HodgeLean.Foundations.WeilPower
open HodgeLean.Foundations.Symplectic HodgeLean.Adapters

namespace HodgeLean.Papers

theorem g32t_baire_step_aux {M : Type*} [TopologicalSpace M] [BaireSpace M]
    {C : Set (Set M)} (hC : C.Countable) (hcl : ∀ Z ∈ C, IsClosed Z) {U : Set M}
    (hU : IsOpen U) (hne : U.Nonempty) (hsub : U ⊆ ⋃₀ C) :
    ∃ Z ∈ C, (interior Z).Nonempty := by
  let _ : BaireSpace U := hU.baireSpace
  let _ : Nonempty U := hne.to_subtype
  let _ : Countable C := hC.to_subtype
  let G : C → Set U := fun Z ↦ Subtype.val ⁻¹' (Z : Set M)
  have hGclosed : ∀ Z, IsClosed (G Z) := fun Z ↦
    (hcl Z Z.property).preimage continuous_subtype_val
  have hGcover : ⋃ Z, G Z = univ := by
    apply eq_univ_of_forall
    intro x
    obtain ⟨Z, hZC, hxZ⟩ := Set.mem_sUnion.1 (hsub x.property)
    exact Set.mem_iUnion.2 ⟨⟨Z, hZC⟩, hxZ⟩
  obtain ⟨Z, x, hx⟩ := nonempty_interior_of_iUnion_of_closed hGclosed hGcover
  obtain ⟨V, hVopen, hV⟩ := (isOpen_interior : IsOpen (interior (G Z))).image_val
  have hxVU : x.1 ∈ V ∩ U := hV ▸ ⟨x, hx, rfl⟩
  refine ⟨Z, Z.property, x.1, interior_maximal ?_ (hVopen.inter hU) hxVU⟩
  intro y hy
  obtain ⟨z, hz, rfl⟩ : y ∈ Subtype.val '' interior (G Z) := hV.symm ▸ hy
  have hzG : z ∈ G Z := interior_subset hz
  change z.1 ∈ (Z : Set M)
  exact hzG

end HodgeLean.Papers
