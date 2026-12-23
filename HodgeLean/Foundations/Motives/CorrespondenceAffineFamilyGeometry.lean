module

public import HodgeLean.Foundations.Motives.CorrespondenceProjectiveImmersion
public import HodgeLean.Foundations.Motives.CorrespondenceAffineFamilyImmersion
public import HodgeLean.Adapters.NormalConeB4aGysinClass

@[expose] public section

/-! # Geometric properties of the ambient affine family
-/

noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open HodgeLean.Adapters HodgeLean.Foundations
namespace HodgeLean.Foundations.Motives
set_option maxHeartbeats 400000
set_option maxRecDepth 4000
set_option backward.isDefEq.respectTransparency false

/-- The actual ambient affine family has the finiteness, separation and
smoothness properties needed by normalized supported cycle classes. -/
theorem affine_product_family_geometry
    (X : Over (Spec ↧ℂ)) [Smooth X.hom] [IsProjective X.hom] :
    let Z := (pullback (a3n_p X) (a3m_Pnκ 1 0) : Scheme.{0})
    let h := affineComplexFamilyParameter (a3n_p X)
    let q := h ≫ a3b2_lineToBase ℂ
    Smooth h ∧ IsProper h ∧ IsNoetherian Z ∧
      Smooth q ∧ QuasiCompact q ∧ IsSeparated q := by
  intro Z h q
  letI : Smooth h := MorphismProperty.of_isPullback
    (affine_product_parameter_isPullback X) (inferInstance : Smooth X.hom)
  letI : IsProper h := MorphismProperty.of_isPullback
    (affine_product_parameter_isPullback X) (inferInstance : IsProper X.hom)
  letI : Smooth q := a3b4a_gysin_ambient_smooth h rfl
  letI : IsLocallyNoetherian Z := LocallyOfFiniteType.isLocallyNoetherian q
  letI : TopologicalSpace.NoetherianSpace Z :=
    (pullback.fst (a3n_p X) (a3m_Pnκ 1 0)).isEmbedding.noetherianSpace
  letI : IsNoetherian Z :=
    { toIsLocallyNoetherian := LocallyOfFiniteType.isLocallyNoetherian q
      toCompactSpace := TopologicalSpace.NoetherianSpace.compactSpace Z }
  have hq : q = pullback.fst (a3n_p X) (a3m_Pnκ 1 0) ≫ (a3n_T X).hom := by
    calc
      q = (pullback.fst (a3n_p X) (a3m_Pnκ 1 0) ≫ (a3n_q X).left) ≫ X.hom :=
        (affine_product_parameter_isPullback X).w.symm
      _ = _ := by rw [Category.assoc, (a3n_q X).w]
  letI : IsSeparated q := by rw [hq]; infer_instance
  exact ⟨inferInstance, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance⟩

/-- The actual ambient affine fibres are integral, smooth and projective
over the complex base through their original structure maps. -/
theorem affine_product_fibre_geometry
    (X : Over (Spec ↧ℂ)) [IsIntegral X.left] [Smooth X.hom] [IsProjective X.hom]
    (c : ℂ) :
    let h := affineComplexFamilyParameter (a3n_p X)
    let S := (pullback h (a3b2_point ℂ c) : Scheme.{0})
    let qs := pullback.fst h (a3b2_point ℂ c) ≫ h ≫ a3b2_lineToBase ℂ
    IsIntegral S ∧ Smooth qs ∧ IsProjective qs := by
  intro h S qs
  let r := pullback.fst h (a3b2_point ℂ c) ≫
    pullback.fst (a3n_p X) (a3m_Pnκ 1 0) ≫ (a3n_q X).left
  letI : IsIso r := affine_product_fibre_projection_isIso X c
  letI : IsIntegral S := IsIntegral.of_isIso (inv r)
  have he : qs = r ≫ X.hom := by
    have hw := congrArg (fun m => pullback.fst h (a3b2_point ℂ c) ≫ m)
      (affine_product_parameter_isPullback X).w
    simpa only [qs, r, Category.assoc] using hw.symm
  rw [he]
  exact ⟨inferInstance, inferInstance, projective_precompose_closedImmersion r X.hom⟩

end HodgeLean.Foundations.Motives
