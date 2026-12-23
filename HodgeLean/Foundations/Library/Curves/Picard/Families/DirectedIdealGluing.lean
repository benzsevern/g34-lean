module

public import HodgeLean.Foundations.Library.Curves.Picard.Families.Defs
public import Mathlib.AlgebraicGeometry.RelativeGluing

@[expose] public section

/-! # Ideal descent on locally directed scheme open covers
-/

noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
namespace HodgeLean.Foundations.Curves.Picard.Families
namespace DirectedIdealGluing
set_option maxHeartbeats 200000
set_option synthInstance.maxHeartbeats 200000
set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

variable {X : Scheme} (U : X.OpenCover) [Category U.I₀] [U.LocallyDirected]
    (J : ∀ i, (U.X i).IdealSheafData)
    (hJ : ∀ {i j} (f : i ⟶ j), (J j).comap (U.functorOfLocallyDirected.map f) = J i)

/-- A compatible ideal restriction induces the literal closed-subscheme map.
Source: Mathlib, Scheme.IdealSheafData.subschemeMap. -/
def transition {i j : U.I₀} (f : i ⟶ j) : (J i).subscheme ⟶ (J j).subscheme :=
  (J i).subschemeMap (J j) (U.functorOfLocallyDirected.map f)
    (Scheme.IdealSheafData.le_map_iff_comap_le.mpr (hJ f).le)

@[reassoc]
theorem transition_immersion {i j : U.I₀} (f : i ⟶ j) :
    transition U J hJ f ≫ (J j).subschemeι =
      (J i).subschemeι ≫ U.functorOfLocallyDirected.map f :=
  Scheme.IdealSheafData.subschemeMap_subschemeι _ _ _ _

/-- Closed subschemes of the compatible ideals form a scheme diagram.
Source: Mathlib, Scheme.IdealSheafData.subschemeMap_subschemeι. -/
def subschemeFunctor : U.I₀ ⥤ Scheme where
  obj i := (J i).subscheme
  map f := transition U J hJ f
  map_id i := by
    apply (cancel_mono (J i).subschemeι).mp
    rw [transition_immersion, CategoryTheory.Functor.map_id]
    change (J i).subschemeι ≫ 𝟙 (U.X i) = 𝟙 (J i).subscheme ≫ (J i).subschemeι
    exact (Category.comp_id _).trans (Category.id_comp _).symm
  map_comp f g := by
    apply (cancel_mono (J _).subschemeι).mp
    rw [transition_immersion, Category.assoc, transition_immersion,
      ← Category.assoc, transition_immersion, Category.assoc, CategoryTheory.Functor.map_comp]

/-- The immersion squares of the compatible ideal restrictions are pullbacks.
Source: Mathlib, AlgebraicGeometry.isPullback_of_isClosedImmersion. -/
theorem transition_isPullback {i j : U.I₀} (f : i ⟶ j) :
    IsPullback (J i).subschemeι (transition U J hJ f)
      (U.functorOfLocallyDirected.map f) (J j).subschemeι := by
  apply isPullback_of_isClosedImmersion
  · exact (transition_immersion U J hJ f).symm
  · rw [Scheme.IdealSheafData.ker_subschemeι, Scheme.IdealSheafData.ker_subschemeι, hJ f]

/-- Relative gluing data for the compatible closed subschemes.
Source: Mathlib, Scheme.Cover.RelativeGluingData. -/
def relativeData : U.RelativeGluingData where
  functor := subschemeFunctor U J hJ
  natTrans := {
    app := fun i => (J i).subschemeι
    naturality := fun _ _ f => transition_immersion U J hJ f }
  equifibered := fun _ _ f => (transition_isPullback U J hJ f).flip

variable [Small.{0} U.I₀] [Quiver.IsThin U.I₀]

/-- The glued local subschemes embed as a closed subscheme of the original scheme.
Source: Mathlib, Scheme.Cover.RelativeGluingData.isPullback_natTrans_ι_toBase;
IsZariskiLocalAtTarget.of_openCover for IsClosedImmersion. -/
theorem toBase_isClosedImmersion : IsClosedImmersion (relativeData U J hJ).toBase := by
  apply IsZariskiLocalAtTarget.of_openCover (P := @IsClosedImmersion) U
  intro i
  let d := relativeData U J hJ
  have sq := d.isPullback_natTrans_ι_toBase i
  change IsClosedImmersion (pullback.snd d.toBase (U.f i))
  rw [← MorphismProperty.cancel_left_of_respectsIso (P := @IsClosedImmersion)
    sq.flip.isoPullback.hom, sq.flip.isoPullback_hom_snd]
  change IsClosedImmersion (J i).subschemeι
  infer_instance

/-- The actual ideal of the relatively glued closed subscheme.
Source: Mathlib, Scheme.Hom.ker. -/
def gluedIdeal : X.IdealSheafData := (relativeData U J hJ).toBase.ker

/-- The glued ideal restricts to each specified local ideal.
Source: Mathlib, Scheme.IdealSheafData.ker_fst_of_isClosedImmersion. -/
theorem gluedIdeal_comap (i : U.I₀) : (gluedIdeal U J hJ).comap (U.f i) = J i := by
  let d := relativeData U J hJ
  haveI : IsClosedImmersion d.toBase := toBase_isClosedImmersion U J hJ
  have sq := d.isPullback_natTrans_ι_toBase i
  change d.toBase.ker.comap (U.f i) = J i
  rw [← Scheme.IdealSheafData.ker_fst_of_isClosedImmersion]
  rw [← Scheme.Hom.ker_comp_of_isIso sq.isoPullback.hom, sq.isoPullback_hom_fst]
  exact (J i).ker_subschemeι

end DirectedIdealGluing
end HodgeLean.Foundations.Curves.Picard.Families
