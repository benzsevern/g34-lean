module

public import HodgeLean.Foundations.Motives.CorrespondenceAffineProductFibreStructure

@[expose] public section

/-! # Canonical fibre maps over the original complex base
-/
noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open HodgeLean.Adapters HodgeLean.Foundations
namespace HodgeLean.Foundations.Motives
set_option maxHeartbeats 200000
set_option backward.isDefEq.respectTransparency false

/-- The literal affine family fibre with its original structure morphism.
Source: Mathlib `CategoryTheory.Limits.pullback`; `affine_product_fibre_structure`. -/
abbrev affineProductFibre (X : Over (Spec ↧ℂ)) (c : ℂ) : Over (Spec ↧ℂ) :=
  Over.mk (pullback.fst (affineComplexFamilyParameter (a3n_p X)) (a3b2_point ℂ c) ≫
    affineComplexFamilyParameter (a3n_p X) ≫ a3b2_lineToBase ℂ)

/-- The canonical projection of the actual affine fibre to the original variety.
Source: Mathlib `Over.homMk`; `affine_product_fibre_structure`. -/
def affineProductFibreProjection (X : Over (Spec ↧ℂ)) (c : ℂ) :
    affineProductFibre X c ⟶ X :=
  Over.homMk
    (pullback.fst (affineComplexFamilyParameter (a3n_p X)) (a3b2_point ℂ c) ≫
      pullback.fst (a3n_p X) (a3m_Pnκ 1 0) ≫ (a3n_q X).left)
    (affine_product_fibre_structure X c).symm

/-- The canonical projection is an isomorphism over the complex base. -/
theorem affineProductFibreProjection_isIso (X : Over (Spec ↧ℂ)) (c : ℂ) :
    IsIso (affineProductFibreProjection X c) := by
  letI : IsIso (affineProductFibreProjection X c).left :=
    affine_product_fibre_projection_isIso X c
  letI : IsIso ((Over.forget (Spec ↧ℂ)).map (affineProductFibreProjection X c)) := by
    change IsIso (affineProductFibreProjection X c).left
    infer_instance
  exact isIso_of_reflects_iso (affineProductFibreProjection X c) (Over.forget _)

#print axioms affineProductFibreProjection_isIso
end HodgeLean.Foundations.Motives
