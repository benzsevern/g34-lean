module

public import HodgeLean.Foundations.Motives.CorrespondenceAffineProductFibreMaps
public import HodgeLean.Foundations.Motives.CorrespondenceAffineProductOverIso

@[expose] public section

/-! # Sections supplied by the inverse of the canonical fibre projection
-/
noncomputable section
open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory
open AlgebraicGeometry HodgeLean.Adapters HodgeLean.Foundations
namespace HodgeLean.Foundations.Motives
set_option maxHeartbeats 200000
set_option backward.isDefEq.respectTransparency false

/-- The actual fibre inclusion, over the original complex base.
Source: Mathlib `CategoryTheory.Limits.pullback.fst` and `Over.homMk`. -/
def affineProductFibreInclusion (X : Over (Spec ↧ℂ)) (c : ℂ) :
    affineProductFibre X c ⟶
      Over.mk (affineComplexFamilyParameter (a3n_p X) ≫ a3b2_lineToBase ℂ) :=
  Over.homMk (pullback.fst (affineComplexFamilyParameter (a3n_p X)) (a3b2_point ℂ c)) rfl

/-- The section obtained from the actual inverse fibre projection and inclusion.
Source: Mathlib `CategoryTheory.inv`; `affineProductFibreProjection_isIso`. -/
def affineProductSection (X : Over (Spec ↧ℂ)) (c : ℂ) :
    X ⟶ Over.mk (affineComplexFamilyParameter (a3n_p X) ≫ a3b2_lineToBase ℂ) := by
  letI := affineProductFibreProjection_isIso X c
  exact inv (affineProductFibreProjection X c) ≫ affineProductFibreInclusion X c

/-- The first product coordinate of the actual section is the identity. -/
theorem affineProductSection_fst (X : Over (Spec ↧ℂ)) (c : ℂ) :
    affineProductSection X c ≫ (affineProductOverIso X).hom ≫
      CartesianMonoidalCategory.fst X (Over.mk (a3b2_lineToBase ℂ)) = 𝟙 X := by
  letI := affineProductFibreProjection_isIso X c
  have hi : affineProductFibreInclusion X c ≫ (affineProductOverIso X).hom ≫
      CartesianMonoidalCategory.fst X (Over.mk (a3b2_lineToBase ℂ)) =
      affineProductFibreProjection X c := by
    apply Over.OverMorphism.ext
    change pullback.fst (affineComplexFamilyParameter (a3n_p X)) (a3b2_point ℂ c) ≫
      (affine_product_parameter_isPullback X).isoPullback.hom ≫
        pullback.fst X.hom (a3b2_lineToBase ℂ) = _
    rw [(affine_product_parameter_isPullback X).isoPullback_hom_fst]
    rfl
  unfold affineProductSection
  rw [Category.assoc, hi, IsIso.inv_hom_id]

/-- The second product coordinate of the actual section is its original
polynomial evaluation morphism. -/
theorem affineProductSection_snd_left (X : Over (Spec ↧ℂ)) (c : ℂ) :
    (affineProductSection X c ≫ (affineProductOverIso X).hom ≫
      CartesianMonoidalCategory.snd X (Over.mk (a3b2_lineToBase ℂ))).left =
        X.hom ≫ a3b2_point ℂ c := by
  letI := affineProductFibreProjection_isIso X c
  have hi : (affineProductFibreInclusion X c).left ≫ (affineProductOverIso X).hom.left ≫
      pullback.snd X.hom (a3b2_lineToBase ℂ) =
      pullback.snd (affineComplexFamilyParameter (a3n_p X)) (a3b2_point ℂ c) ≫
        a3b2_point ℂ c := by
    change pullback.fst (affineComplexFamilyParameter (a3n_p X)) (a3b2_point ℂ c) ≫
      (affine_product_parameter_isPullback X).isoPullback.hom ≫
        pullback.snd X.hom (a3b2_lineToBase ℂ) = _
    rw [(affine_product_parameter_isPullback X).isoPullback_hom_snd, pullback.condition]
  have hs : (affineProductFibre X c).hom =
      pullback.snd (affineComplexFamilyParameter (a3n_p X)) (a3b2_point ℂ c) := by
    exact (a3b4a_fibre_snd (affineComplexFamilyParameter (a3n_p X)) rfl c).symm.trans
      (Category.comp_id _)
  have hw := Over.w (inv (affineProductFibreProjection X c))
  rw [hs] at hw
  change (inv (affineProductFibreProjection X c)).left ≫
    ((affineProductFibreInclusion X c).left ≫ (affineProductOverIso X).hom.left ≫
      pullback.snd X.hom (a3b2_lineToBase ℂ)) = _
  rw [hi, ← Category.assoc, hw]

#print axioms affineProductSection_snd_left
#print axioms affineProductSection_fst
end HodgeLean.Foundations.Motives
