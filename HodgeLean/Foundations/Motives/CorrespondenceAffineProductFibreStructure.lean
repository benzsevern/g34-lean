module

public import HodgeLean.Foundations.Motives.CorrespondenceAffineFamilyGeometry

@[expose] public section

/-! # The structure morphism of the literal affine family fibre
-/
noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open HodgeLean.Adapters HodgeLean.Foundations
namespace HodgeLean.Foundations.Motives
set_option maxHeartbeats 200000

/-- The original fibre structure morphism agrees with its isomorphic
projection to the original variety followed by that variety's structure map. -/
theorem affine_product_fibre_structure (X : Over (Spec ↧ℂ)) (c : ℂ) :
    pullback.fst (affineComplexFamilyParameter (a3n_p X)) (a3b2_point ℂ c) ≫
      affineComplexFamilyParameter (a3n_p X) ≫ a3b2_lineToBase ℂ =
    (pullback.fst (affineComplexFamilyParameter (a3n_p X)) (a3b2_point ℂ c) ≫
      pullback.fst (a3n_p X) (a3m_Pnκ 1 0) ≫ (a3n_q X).left) ≫ X.hom := by
  have hw := congrArg
    (fun m => pullback.fst (affineComplexFamilyParameter (a3n_p X)) (a3b2_point ℂ c) ≫ m)
    (affine_product_parameter_isPullback X).w
  simpa only [Category.assoc] using hw.symm

#print axioms affine_product_fibre_structure
end HodgeLean.Foundations.Motives
