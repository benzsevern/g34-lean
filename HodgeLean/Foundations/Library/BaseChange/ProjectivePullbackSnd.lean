module

public import HodgeConjecture.Definitions.AlgebraicGeometry.ProjectiveSpace

@[expose] public section

/-! Base change of projective presentations and projective morphisms. -/
noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
namespace HodgeLean.Foundations.Library.BaseChange
attribute [local instance] MvPolynomial.gradedAlgebra

namespace ProjectivePullbackSnd

abbrev projTerminal (K : Type) :=
  terminal.from (Proj (MvPolynomial.homogeneousSubmodule K (ULift.{0} ℤ)))
abbrev projProjection (K : Type) (S : Scheme.{0}) :=
  pullback.fst (terminal.from S) (projTerminal K)

def projectivePullbackIso {X S : Scheme.{0}} (K : Type) (f : X ⟶ S) :
    pullback (terminal.from X) (projTerminal K) ≅ pullback f (projProjection K S) where
  hom := pullback.lift (projProjection K X)
    (pullback.lift (projProjection K X ≫ f)
      (pullback.snd (terminal.from X) (projTerminal K)) (Subsingleton.elim _ _))
    (by simp only [pullback.lift_fst])
  inv := pullback.lift (pullback.fst f (projProjection K S))
    (pullback.snd f (projProjection K S) ≫
      pullback.snd (terminal.from S) (projTerminal K)) (Subsingleton.elim _ _)
  hom_inv_id := by
    apply pullback.hom_ext <;>
      simp only [Category.assoc, pullback.lift_fst, pullback.lift_snd,
        pullback.lift_fst_assoc, pullback.lift_snd_assoc, Category.id_comp]
  inv_hom_id := by
    apply pullback.hom_ext
    · simp only [Category.assoc, pullback.lift_fst, pullback.lift_snd,
        pullback.lift_fst_assoc, pullback.lift_snd_assoc, Category.id_comp]
    · apply pullback.hom_ext
      · simp only [Category.assoc, pullback.lift_fst, pullback.lift_snd,
          pullback.lift_fst_assoc, pullback.lift_snd_assoc, Category.id_comp, pullback.condition]
      · simp only [Category.assoc, pullback.lift_fst, pullback.lift_snd,
          pullback.lift_fst_assoc, pullback.lift_snd_assoc, Category.id_comp]

end ProjectivePullbackSnd

/-- The canonical comparison of projective space with its base change. -/
def projectiveBaseChangeIso {X S : Scheme.{0}} (K : Type) (f : X ⟶ S) :
    ProjectiveSpace K X ≅ pullback f (ProjectiveSpace.toBase K S) :=
  ProjectivePullbackSnd.projectivePullbackIso K f

/-- Pull back the specified closed immersion and keep its ambient dimension. -/
def projectivePresentationBaseChange {X S T : Scheme.{0}} {f : X ⟶ S}
    (P : ProjectiveSpace.Presentation f) (g : T ⟶ S) :
    ProjectiveSpace.Presentation (pullback.snd f g) := by
  let K := Fin (P.ambientDimension + 1)
  let j := pullback.map f g (ProjectiveSpace.toBase K S) g
    P.immersion (𝟙 T) (𝟙 S)
    (by simpa using P.immersion_toBase.symm) (by simp)
  letI : IsClosedImmersion P.immersion := P.isClosedImmersion
  letI : MorphismProperty.IsStableUnderComposition @IsClosedImmersion :=
    MorphismProperty.IsMultiplicative.toIsStableUnderComposition
  letI : IsClosedImmersion j := MorphismProperty.pullbackMap
    (P := @IsClosedImmersion) (i₁ := P.immersion) (i₂ := 𝟙 T)
    (by infer_instance) (by infer_instance)
    (by simpa using P.immersion_toBase.symm) (by simp)
  refine { ambientDimension := P.ambientDimension
           immersion := j ≫ (pullbackSymmetry _ _).hom ≫ (projectiveBaseChangeIso K g).inv
           immersion_toBase := ?_ }
  have he : (projectiveBaseChangeIso K g).inv ≫ ProjectiveSpace.toBase K T =
      pullback.fst g (ProjectiveSpace.toBase K S) := by
    change (ProjectivePullbackSnd.projectivePullbackIso K g).inv ≫ ProjectivePullbackSnd.projProjection K T =
      pullback.fst g (ProjectivePullbackSnd.projProjection K S)
    exact pullback.lift_fst _ _ _
  change (j ≫ (pullbackSymmetry _ _).hom ≫ (projectiveBaseChangeIso K g).inv) ≫
    ProjectiveSpace.toBase K T = pullback.snd f g
  simp only [Category.assoc, he, pullbackSymmetry_hom_comp_fst, j,
    pullback.map, pullback.lift_snd, Category.comp_id]

/-- A projective morphism stays projective under the specified pullback. -/
theorem projective_pullback_snd {X S T : Scheme.{0}} (f : X ⟶ S) (g : T ⟶ S)
    [IsProjective f] : IsProjective (pullback.snd f g) := by
  obtain ⟨P⟩ := (inferInstance : IsProjective f).nonempty_presentation
  exact ⟨⟨projectivePresentationBaseChange P g⟩⟩

#print axioms projective_pullback_snd
end HodgeLean.Foundations.Library.BaseChange
