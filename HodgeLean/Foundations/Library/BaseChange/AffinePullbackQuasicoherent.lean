/-
This file contains code copied or adapted from the upstream work named below. The code has been modified.

Upstream project: NYLL, https://github.com/n-yamaguchi-0729/NYLL
Commit: 21896ca9a10770a5ae31421357b003e76d06c965
File: Nyll/SchemeTheory/Modules/Quasicoherent/QuasicoherentLocal.lean
  Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Licence: Apache License, Version 2.0 (see the file LICENSE).
-/
module

public import HodgeLean.Foundations.Library.BaseChange.AffineOpenTensorEquiv
public import HodgeLean.Foundations.Library.BaseChange.AffineCoverPullback
public import HodgeLean.Ported.NYLL.SchemeTheory.Modules.Quasicoherent.QuasicoherentLocal

@[expose] public section

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open CategoryTheory CategoryTheory.Limits TopologicalSpace
namespace AlgebraicGeometry.Scheme.Modules
universe u

/- The following presentation transports use the construction in
QuasicoherentLocal.lean for the selected inverse-image affine cover. -/
namespace AffinePullbackQuasicoherent

def pullbackPresentationOfSpec
    {R : CommRingCat.{u}} (M : (Spec R).Modules) [M.IsQuasicoherent] :
    M.Presentation := by
  let G : ModuleCat.{u} R := (moduleSpecΓFunctor (R := R)).obj M
  let A : SheafOfModules.{u} (Spec R).ringCatSheaf := tilde (R := R) G
  let B : SheafOfModules.{u} (Spec R).ringCatSheaf := M
  let P : A.Presentation :=
    presentationTilde (R := R) G Set.univ (Submodule.span_univ) _ (Submodule.span_eq _)
  let f : (tilde (R := R) G : (Spec R).Modules) ⟶ M :=
    Scheme.Modules.fromTildeΓ (R := R) M
  have hf : IsIso (C := (Spec R).Modules) f :=
    isIso_fromTildeΓ_of_isQuasicoherent (R := R) M
  let eScheme : (tilde (R := R) G : (Spec R).Modules) ≅ M :=
    asIso (C := (Spec R).Modules) f
  let e : A ≅ B := (sheafOfModulesEquivalence (Spec R)).functor.mapIso eScheme
  have : IsIso e.hom := inferInstance
  exact SheafOfModules.Presentation.ofIsIso
    (R := (Spec R).ringCatSheaf) (M := A) (N := B) e.hom P

end AffinePullbackQuasicoherent

local notation "pullbackPresentationOfSpec" => AffinePullbackQuasicoherent.pullbackPresentationOfSpec

namespace AffinePullbackQuasicoherent

def pullbackPresentationOver
    {X : Scheme.{u}} (M : X.Modules) (U : X.Opens)
    (P : (M.restrict U.ι).Presentation) : (M.over U).Presentation := by
  let e : (overEquiv U).inverse.obj (M.restrict U.ι) ≅ M.over U :=
    (overEquiv U).inverse.mapIso ((overFunctorEquiv U).app M).symm ≪≫
      ((overEquiv U).unitIso.app (M.over U)).symm
  let F := (sheafOfModulesEquivalence U.toScheme).inverse ⋙ (overEquiv U).inverse
  have : PreservesColimitsOfSize.{u, u} (sheafOfModulesEquivalence U.toScheme).inverse :=
    (sheafOfModulesEquivalence U.toScheme).symm.toAdjunction.leftAdjoint_preservesColimits
  have : PreservesColimitsOfSize.{u, u} (overEquiv U).inverse :=
    (overEquiv U).symm.toAdjunction.leftAdjoint_preservesColimits
  have : PreservesColimitsOfSize.{u, u} F := comp_preservesColimits _ _
  let Q : ((overEquiv U).inverse.obj (M.restrict U.ι)).Presentation :=
    P.map F (U.sheafOfModulesEquivOverInverseUnit X.ringCatSheaf).symm
  exact Q.ofIsIso e.hom

end AffinePullbackQuasicoherent

local notation "pullbackPresentationOver" => AffinePullbackQuasicoherent.pullbackPresentationOver

namespace AffinePullbackQuasicoherent

def pullbackPresentationOfAffineRestriction
    {X : Scheme.{u}} (M : X.Modules) (U : X.Opens) (hU : IsAffineOpen U)
    (P : (M.restrict hU.fromSpec).Presentation) : (M.over U).Presentation := by
  let e : restrictFunctor hU.fromSpec ⋙ restrictFunctor hU.isoSpec.hom ≅
      restrictFunctor U.ι :=
    (restrictFunctorComp hU.isoSpec.hom hU.fromSpec).symm ≪≫
      restrictFunctorCongr hU.isoSpec_hom_fromSpec
  let A : SheafOfModules.{u} U.toScheme.ringCatSheaf :=
    (M.restrict hU.fromSpec).restrict hU.isoSpec.hom
  let B : SheafOfModules.{u} U.toScheme.ringCatSheaf := M.restrict U.ι
  let eM : A ≅ B := (sheafOfModulesEquivalence U.toScheme).functor.mapIso (e.app M)
  have : IsIso eM.hom := inferInstance
  let P' : A.Presentation := presentationRestrict hU.isoSpec.hom P
  let Q : (M.restrict U.ι).Presentation :=
    SheafOfModules.Presentation.ofIsIso
      (R := U.toScheme.ringCatSheaf) (M := A) (N := B) eM.hom P'
  exact pullbackPresentationOver M U Q

end AffinePullbackQuasicoherent

local notation "pullbackPresentationOfAffineRestriction" => AffinePullbackQuasicoherent.pullbackPresentationOfAffineRestriction

/-- Affine scalar extension carries the original quasicoherent affine sheaf to a tilde sheaf. -/
theorem affineSpecPullback_isQuasicoherent
    (R S : CommRingCat.{u}) (ε : R ⟶ S) (M : (Spec R).Modules)
    [M.IsQuasicoherent] : ((pullback (Spec.map ε)).obj M).IsQuasicoherent := by
  let G : ModuleCat.{u} R := (moduleSpecΓFunctor (R := R)).obj M
  let e : ((pullback (Spec.map ε)).obj M) ≅
      (tilde.functor S).obj ((ModuleCat.extendScalars ε.hom).obj G) :=
    ((pullback (Spec.map ε)).mapIso (asIso M.fromTildeΓ)).symm ≪≫
      (HodgeLean.Foundations.Program.s2e_affine_pullback_tilde_iso R S ε).app G
  exact (SheafOfModules.isQuasicoherent (Spec S).ringCatSheaf).prop_of_iso
    ((sheafOfModulesEquivalence (Spec S)).functor.mapIso e.symm)
    (inferInstanceAs (((tilde.functor S).obj
      ((ModuleCat.extendScalars ε.hom).obj G)).IsQuasicoherent))

/-- Pullback along an affine morphism is quasicoherent, as seen on the
actual inverse images of a chosen ordered affine cover.
Source: Stacks Project, Tag 01LA, item (7), pullback of quasicoherent modules. -/
theorem affinePullback_isQuasicoherent
    {X Y : Scheme.{u}} (p : Y ⟶ X) [IsAffineHom p]
    (M : X.Modules) [M.IsQuasicoherent] (K : X.OrderedAffineCover) :
    ((pullback p).obj M).IsQuasicoherent := by
  let N := (pullback p).obj M
  let q : N.QuasicoherentData :=
    { I := K.ι
      X := fun i => p ⁻¹ᵁ K.U i
      coversTop := by
        rw [Opens.coversTop_iff]
        exact Scheme.Hom.iSup_preimage_eq_top p K.iSup_eq_top
      presentation := fun i => by
        let U := K.U i
        let V := p ⁻¹ᵁ U
        have hU : IsAffineOpen U := K.isAffineOpen i
        have hV : IsAffineOpen V := hU.preimage p
        let M₀ := (pullback hU.fromSpec).obj M
        letI : M₀.IsQuasicoherent :=
          HodgeLean.Foundations.Library.BaseChange.affineChartPullback_quasicoherent M U hU
        let M₁ := (pullback (Spec.map (p.app U))).obj M₀
        letI : M₁.IsQuasicoherent :=
          affineSpecPullback_isQuasicoherent Γ(X, U) Γ(Y, V) (p.app U) M₀
        let e := HodgeLean.Foundations.Library.BaseChange.affineChartPullbackIso p M U hU hV
        letI : ((pullback hV.fromSpec).obj N).IsQuasicoherent :=
          (SheafOfModules.isQuasicoherent (Spec Γ(Y, V)).ringCatSheaf).prop_of_iso
            ((sheafOfModulesEquivalence (Spec Γ(Y, V))).functor.mapIso e.symm)
            (inferInstanceAs M₁.IsQuasicoherent)
        letI : (N.restrict hV.fromSpec).IsQuasicoherent :=
          (SheafOfModules.isQuasicoherent (Spec Γ(Y, V)).ringCatSheaf).prop_of_iso
            ((sheafOfModulesEquivalence (Spec Γ(Y, V))).functor.mapIso
              ((restrictFunctorIsoPullback hV.fromSpec).app N).symm)
            (inferInstanceAs (((pullback hV.fromSpec).obj N).IsQuasicoherent))
        exact pullbackPresentationOfAffineRestriction N V hV
          (pullbackPresentationOfSpec (N.restrict hV.fromSpec)) }
  exact q.isQuasicoherent

#print axioms affineSpecPullback_isQuasicoherent
#print axioms affinePullback_isQuasicoherent
end AlgebraicGeometry.Scheme.Modules
