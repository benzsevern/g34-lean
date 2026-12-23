module

public import HodgeLean.Foundations.Motives.CorrespondencePrimePushSmoothNeighbourhood

@[expose] public section

/-! # The original proper prime coefficient as a local finite-map rank
-/
noncomputable section
open CategoryTheory AlgebraicGeometry AlgebraicGeometry.ComplexPoint TopologicalSpace Classical
open HodgeLean.RealDefs HodgeLean.Adapters
namespace HodgeLean.Foundations.Motives
set_option maxHeartbeats 400000
set_option maxRecDepth 4000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

/-- On any finite flat affine component neighbourhood the local map rank is exactly
the original proper prime degree, at every target point.
Source: Fulton, Intersection Theory, second edition, §1.4 and Proposition 1.7. -/
theorem component_finite_flat_rank_original_degree {X Y : Over (Spec ↧ℂ)}
    [LocallyOfFiniteType X.hom] [LocallyOfFiniteType Y.hom]
    (f : X ⟶ Y) (w : X.left)
    (h : a2r_component X w ⟶ a2r_component Y (f.left w))
    (hcomm : h.left ≫ cycleComponentι Y.left (f.left w) = cycleComponentι X.left w ≫ f.left)
    (V : (a2r_component Y (f.left w)).left.Opens)
    (hy : genericPoint (a2r_component Y (f.left w)).left ∈ V) (hV : IsAffineOpen V)
    [IsFinite (h.left ∣_ V)] [Flat (h.left ∣_ V)] (y : V.toScheme) :
    (h.left ∣_ V).finrank y = a1p_degree f.left w := by
  have hx : genericPoint (a2r_component X w).left ∈ h.left ⁻¹ᵁ V := by
    change h.left (genericPoint (a2r_component X w).left) ∈ V
    rw [component_factor_genericPoint f w h hcomm]
    exact hy
  letI : Nonempty (h.left ⁻¹ᵁ V) := ⟨⟨_, hx⟩⟩
  letI : Nonempty V := ⟨⟨_, hy⟩⟩
  letI : IsAffine V.toScheme := hV
  have hxgen : genericPoint (h.left ⁻¹ᵁ V).toScheme ∈
      genericPoints (h.left ⁻¹ᵁ V).toScheme := by
    rw [genericPoints_eq_singleton]
    exact Set.mem_singleton _
  have hdom := flat_image_mem_genericPoints (h.left ∣_ V) _ hxgen
  rw [genericPoints_eq_singleton, Set.mem_singleton_iff] at hdom
  rw [affine_finrank_eq_degree (h.left ∣_ V) hdom y,
    generic_degree_morphismRestrict h.left V, component_factor_degree f w h hcomm]

/-- Positive original prime degree makes every finite flat affine component
neighbourhood surjective onto its target open.
Source: Mathlib, Scheme.Hom.one_le_finrank_iff_surjective. -/
theorem component_finite_flat_surjective_of_positive_degree {X Y : Over (Spec ↧ℂ)}
    [LocallyOfFiniteType X.hom] [LocallyOfFiniteType Y.hom]
    (f : X ⟶ Y) (w : X.left) (hdeg : 0 < a1p_degree f.left w)
    (h : a2r_component X w ⟶ a2r_component Y (f.left w))
    (hcomm : h.left ≫ cycleComponentι Y.left (f.left w) = cycleComponentι X.left w ≫ f.left)
    (V : (a2r_component Y (f.left w)).left.Opens)
    (hy : genericPoint (a2r_component Y (f.left w)).left ∈ V) (hV : IsAffineOpen V)
    [IsFinite (h.left ∣_ V)] [Flat (h.left ∣_ V)] :
    Surjective (h.left ∣_ V) := by
  apply (h.left ∣_ V).one_le_finrank_iff_surjective.mp
  intro y
  rw [component_finite_flat_rank_original_degree f w h hcomm V hy hV y]
  exact hdeg

end HodgeLean.Foundations.Motives
