module

public import HodgeLean.Foundations.Motives.CorrespondenceAffineFamilyGeometry
public import HodgeLean.Foundations.Motives.CorrespondenceAffineComponentCycles
public import HodgeLean.Foundations.Motives.CorrespondenceFamilyClasses

@[expose] public section

/-! # Normalized classes on the actual affine component families
-/

noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicTopology.Singular
open HodgeLean.Adapters HodgeLean.Foundations
namespace HodgeLean.Foundations.Motives
set_option maxHeartbeats 400000
set_option maxRecDepth 4000
set_option backward.isDefEq.respectTransparency false

/-- The restricted component image cycle has a normalized supported ambient
class in every degree permitted by its actual component codimension. -/
theorem affine_component_supported_class_exists
    (X : Over (Spec ↧ℂ)) [Smooth X.hom] [IsProjective X.hom]
    (y : (a3n_T X).left) (c : ℕ) (hc : (c : ℕ∞) ≤ Order.coheight y) :
    let h := affineComplexFamilyParameter (a3n_p X)
    let q := h ≫ a3b2_lineToBase ℂ
    let G := affine_product_family_geometry X
    let γ := a3b3_imageCycle
      (affineFamilyImmersion (cycleComponentι (a3n_T X).left y) (a3n_p X)) G.2.2.1
    letI : Smooth q := G.2.2.2.1
    letI : QuasiCompact q := G.2.2.2.2.1
    letI : IsSeparated q := G.2.2.2.2.2
    ∃ β : RelativeCohomology ℚ
      (TopPair.ofSubset (X := a3b4_an q) (a3b4_cycleSupport q γ)ᶜ) (2 * c),
      a3b4_IsCycleClass q γ c β := by
  intro h q G γ
  letI : Smooth q := G.2.2.2.1
  letI : QuasiCompact q := G.2.2.2.2.1
  letI : IsSeparated q := G.2.2.2.2.2
  exact a3b4a_cycleClass_exists_of_codimension q γ c
    (fun x hx => hc.trans (affine_component_imageCycle_codim_bound X y G.2.2.1 x hx))

end HodgeLean.Foundations.Motives
