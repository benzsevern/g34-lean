module

public import HodgeLean.Foundations.Library.Curves.Picard.LineBundles.MatchingEvaluation
public import HodgeLean.Foundations.Library.Curves.Picard.LineBundles.MatchingDualFrames
public import Mathlib.Topology.Sheaves.SheafCondition.Sites

@[expose] public section

/-! # Tensor contraction for reciprocal matching sheaves

The chart calculation makes evaluation locally bijective before sheafification.
-/

set_option backward.isDefEq.respectTransparency false
noncomputable section
open CategoryTheory AlgebraicGeometry
namespace HodgeLean.Foundations.Curves.Picard.LineBundles
namespace Matching
set_option maxHeartbeats 400000
set_option synthInstance.maxHeartbeats 400000
variable {X : Scheme}

/-- Sectionwise tensor evaluation is bijective on opens contained in a chart. -/
theorem evaluationPresheaf_app_bijective (c : Cocycle X) (V : X.Opens)
    (i : c.I) (h : V ≤ c.opens i) :
    Function.Bijective ((evaluationPresheaf c).app (Opposite.op V)) := by
  change Function.Bijective (TensorProduct.lift (evaluationLinear c V))
  exact lift_evaluation_bijective i h

/-- The sectionwise tensor evaluation is locally injective. -/
theorem evaluation_locallyInjective (c : Cocycle X) :
    PresheafOfModules.IsLocallyInjective (Opens.grothendieckTopology X)
      (evaluationPresheaf c) := by
  let φ := (PresheafOfModules.toPresheaf X.ringCatSheaf.obj).map (evaluationPresheaf c)
  constructor
  intro V s t h x hx
  obtain ⟨i, hi⟩ := c.covers x
  let W := V.unop ⊓ c.opens i
  let g : W ⟶ V.unop := homOfLE inf_le_left
  refine ⟨W, g, ?_, ⟨hx, hi⟩⟩
  apply (evaluationPresheaf_app_bijective c W i inf_le_right).injective
  exact (NatTrans.naturality_apply φ g.op s).trans
    ((congrArg (fun a => ((unit X).val.presheaf.map g.op) a) h).trans
      (NatTrans.naturality_apply φ g.op t).symm)

/-- The sectionwise tensor evaluation is locally surjective. -/
theorem evaluation_locallySurjective (c : Cocycle X) :
    PresheafOfModules.IsLocallySurjective (Opens.grothendieckTopology X)
      (evaluationPresheaf c) := by
  constructor
  intro V s x hx
  obtain ⟨i, hi⟩ := c.covers x
  let W := V ⊓ c.opens i
  let g : W ⟶ V := homOfLE inf_le_left
  refine ⟨W, g, ?_, ⟨hx, hi⟩⟩
  exact (evaluationPresheaf_app_bijective c W i inf_le_right).surjective
    ((unit X).val.presheaf.map g.op s)

/-- A locally bijective module map to a sheaf induces an invertible sheaf map. -/
theorem sheafificationLift_isIso {P : X.PresheafOfModules} {M : X.Modules}
    (f : P ⟶ M.val)
    [PresheafOfModules.IsLocallyInjective (Opens.grothendieckTopology X) f]
    [PresheafOfModules.IsLocallySurjective (Opens.grothendieckTopology X) f] :
    IsIso ((PresheafOfModules.sheafificationHomEquiv (𝟙 X.ringCatSheaf.obj)).symm f) := by
  let J := Opens.grothendieckTopology X
  let φ := (PresheafOfModules.toPresheaf X.ringCatSheaf.obj).map f
  haveI : IsIso ((presheafToSheaf J AddCommGrpCat).map φ) :=
    (J.W_iff φ).mp (J.W_of_isLocallyBijective φ)
  haveI : IsIso ((SheafOfModules.toSheaf X.ringCatSheaf).map
      ((PresheafOfModules.sheafificationHomEquiv (𝟙 X.ringCatSheaf.obj)).symm f)) := by
    rw [PresheafOfModules.toSheaf_map_sheafificationHomEquiv_symm,
      Adjunction.homEquiv_counit]
    exact IsIso.comp_isIso
  haveI : IsIso ((Scheme.Modules.toPresheaf X).map
      ((PresheafOfModules.sheafificationHomEquiv (𝟙 X.ringCatSheaf.obj)).symm f)) :=
    inferInstanceAs (IsIso ((sheafToPresheaf J AddCommGrpCat).map
      ((SheafOfModules.toSheaf X.ringCatSheaf).map
        ((PresheafOfModules.sheafificationHomEquiv (𝟙 X.ringCatSheaf.obj)).symm f))))
  exact isIso_of_reflects_iso (C := X.Modules) _ (Scheme.Modules.toPresheaf X)

/-- Evaluation gives an isomorphism after the required sheafification. -/
theorem evaluationHom_isIso (c : Cocycle X) : IsIso (evaluationHom c) := by
  exact @sheafificationLift_isIso X _ (unit X) (evaluationPresheaf c)
    (evaluation_locallyInjective c) (evaluation_locallySurjective c)

/-- The actual tensor inverse comparison for matching-coordinate lines. -/
def contraction (c : Cocycle X) : tensor (line c).module (line c.dual).module ≅ unit X :=
  letI := evaluationHom_isIso c
  asIso (evaluationHom c)

end Matching
end HodgeLean.Foundations.Curves.Picard.LineBundles
