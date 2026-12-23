module

public import HodgeLean.Foundations.Motives.CorrespondenceAffineFamilyGeometry
public import HodgeLean.Foundations.ComplexPointGroup

@[expose] public section

/-! # The actual affine parameter chart as a product over the complex base
-/
noncomputable section
open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory
open AlgebraicGeometry HodgeLean.Adapters HodgeLean.Foundations
namespace HodgeLean.Foundations.Motives
set_option maxHeartbeats 200000
set_option backward.isDefEq.respectTransparency false

/-- The pullback certificate identifies the original affine family with the
categorical product, keeping the original structure morphism.
Source: Mathlib `CategoryTheory.IsPullback.isoPullback`; `affine_product_parameter_isPullback`. -/
def affineProductOverIso (X : Over (Spec ↧ℂ)) :
    Over.mk (affineComplexFamilyParameter (a3n_p X) ≫ a3b2_lineToBase ℂ) ≅
      X ⊗ Over.mk (a3b2_lineToBase ℂ) := by
  let H := affine_product_parameter_isPullback X
  refine Over.isoMk H.isoPullback ?_
  change H.isoPullback.hom ≫ (pullback.fst X.hom (a3b2_lineToBase ℂ) ≫ X.hom) = _
  rw [← Category.assoc, H.isoPullback_hom_fst]
  exact H.w

#print axioms affineProductOverIso
end HodgeLean.Foundations.Motives
