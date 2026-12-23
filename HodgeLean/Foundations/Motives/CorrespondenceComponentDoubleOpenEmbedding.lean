module

public import HodgeLean.Foundations.Motives.CorrespondenceComponentDoubleOpenSupport

@[expose] public section

/-! # Original ambient maps and open embeddings of component double opens -/
noncomputable section
open CategoryTheory AlgebraicGeometry AlgebraicGeometry.ComplexPoint AlgebraicTopology.Singular Classical
open HodgeLean.Adapters Topology
namespace HodgeLean.Foundations.Motives
set_option maxHeartbeats 400000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

/-- The actual support-valued map retains the original scheme inclusion
on every original complex point. -/
theorem componentDoubleOpenSupportMap_coe
    (X : Over (Spec ↧ℂ)) [IsIntegral X.left] [Smooth X.hom] [IsProjective X.hom]
    (w : X.left) (V : (a2r_component X w).left.Opens) (U : V.toScheme.Opens)
    (z : ComplexPoint (openScheme (openScheme (a2r_component X w) V) U)) :
    (componentDoubleOpenSupportMap X w V U z).1 = Point.map (componentDoubleOpenInclusion X w V U) z := by
  simp only [componentDoubleOpenInclusion, Point.map_comp_apply]
  rfl

/-- Both original component open restrictions remain an open embedding
into the original prime support.
Source: Hartshorne, Algebraic Geometry, II.3; subspace topology. -/
theorem componentDoubleOpenSupportMap_isOpenEmbedding
    (X : Over (Spec ↧ℂ)) [IsIntegral X.left] [Smooth X.hom] [IsProjective X.hom]
    (w : X.left) (V : (a2r_component X w).left.Opens) (U : V.toScheme.Opens) :
    IsOpenEmbedding (componentDoubleOpenSupportMap X w V U) := by
  exact (Homeomorph.setCongr (prime_cycle_analytic_support X w).symm).isOpenEmbedding.comp
    ((componentPointSupportHomeomorph X w).isOpenEmbedding.comp
      ((isOpenEmbedding_map_open (a2r_component X w) V).comp
        (isOpenEmbedding_map_open (openScheme (a2r_component X w) V) U)))

/-- The original component restriction square retains both original ambient
inclusions as an equality of the actual scheme morphisms.
Source: Hartshorne, Algebraic Geometry, II.3. -/
theorem componentDoubleOpenInclusion_restriction_square
    {X Y : Over (Spec ↧ℂ)} (f : X ⟶ Y) (w : X.left)
    (h : a2r_component X w ⟶ a2r_component Y (f.left w))
    (hcomm : h.left ≫ cycleComponentι Y.left (f.left w) = cycleComponentι X.left w ≫ f.left)
    (V : (a2r_component Y (f.left w)).left.Opens) (U : V.toScheme.Opens)
    (g : openScheme (openScheme (a2r_component X w) (h.left ⁻¹ᵁ V))
          ((h.left ∣_ V) ⁻¹ᵁ U) ⟶ openScheme (openScheme (a2r_component Y (f.left w)) V) U)
    (hg : g.left = ((h.left ∣_ V) ∣_ U)) :
    componentDoubleOpenInclusion X w (h.left ⁻¹ᵁ V) ((h.left ∣_ V) ⁻¹ᵁ U) ≫ f =
      g ≫ componentDoubleOpenInclusion Y (f.left w) V U := by
  apply Over.OverMorphism.ext
  change (((h.left ∣_ V) ⁻¹ᵁ U).ι ≫ (h.left ⁻¹ᵁ V).ι ≫ cycleComponentι X.left w) ≫ f.left =
    g.left ≫ U.ι ≫ V.ι ≫ cycleComponentι Y.left (f.left w)
  rw [hg]
  simp only [Category.assoc]
  rw [morphismRestrict_ι_assoc, morphismRestrict_ι_assoc, hcomm]

end HodgeLean.Foundations.Motives
