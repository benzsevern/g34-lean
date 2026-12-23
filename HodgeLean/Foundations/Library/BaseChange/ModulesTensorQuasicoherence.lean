module

public import HodgeLean.Foundations.Library.BaseChange.KoszulSplittingStepsDefs
public import HodgeLean.Ported.NYLL.SchemeTheory.Modules.Quasicoherent.QuasicoherentCokernel
public import HodgeLean.Ported.NYLL.SchemeTheory.Modules.Tensor.PullbackMonoidal

/-! # The tensor product of two quasi-coherent modules is quasi-coherent

`modulesTensorQuasicoherent_holds`. Quasi-coherence is checked on the restrictions to the spectra of
the affine opens (`Scheme.Modules.isQuasicoherent_of_affineSpecRestrictions`); restriction along
an open immersion is pullback, which is monoidal (`Scheme.Modules.pullbackTensorObjIso`), so it
suffices to treat `P ⊗ Q` on `Spec R`. There `P ≅ Γ(P)^~` has a presentation
`free I' ⟶ free I ⟶ Γ(P)^~ ⟶ 0` (`presentationTilde`); `- ⊗ Q` is a left adjoint, so `P ⊗ Q` is the
cokernel of `free I' ⊗ Q ⟶ free I ⊗ Q`. Each `free I ⊗ Q` is the coproduct of `I` copies of
`Q ≅ Γ(Q)^~`, the tilde of a coproduct of modules, and cokernels of maps of quasi-coherent modules
are quasi-coherent (`Scheme.Modules.isQuasicoherent_cokernel`).
-/

@[expose] public section

noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory
open HodgeLean.Foundations.Library.BaseChange.KoszulSplittingSteps (ModulesTensorQuasicoherent)

namespace HodgeLean.Foundations.Library.BaseChange.ModulesTensorQuasicoherence

universe u

/-- On an affine scheme, `free I ⊗ Q` is quasi-coherent for a quasi-coherent module `Q`: it is the
coproduct of `I` copies of `Q ≅ Γ(Q)^~`, which is the tilde of a coproduct of modules. -/
theorem free_tensor_isQuasicoherent {R : CommRingCat.{u}} (I : Type u) (Q : (Spec R).Modules)
    [Q.IsQuasicoherent] :
    ((tensorRight Q).obj
      (SheafOfModules.free (R := (Spec R).ringCatSheaf) I)).IsQuasicoherent := by
  let B : ModuleCat.{u} R := (moduleSpecΓFunctor (R := R)).obj Q
  let f : (tilde.functor R).obj B ⟶ Q := Scheme.Modules.fromTildeΓ (R := R) Q
  have hf : IsIso (C := (Spec R).Modules) f :=
    Scheme.Modules.isIso_fromTildeΓ_of_isQuasicoherent (R := R) Q
  let eQ : (tilde.functor R).obj B ≅ Q := asIso (C := (Spec R).Modules) f
  have : PreservesColimitsOfSize.{u, u} (tilde.functor R) :=
    (tilde.adjunction (R := R)).leftAdjoint_preservesColimits
  have : PreservesColimitsOfSize.{u, u} (tensorRight Q) :=
    (Adjunction.ofIsLeftAdjoint (tensorRight Q)).leftAdjoint_preservesColimits
  let e : (tensorRight Q).obj (SheafOfModules.free (R := (Spec R).ringCatSheaf) I) ≅
      (tilde.functor R).obj (∐ fun _ : I => B) :=
    PreservesCoproduct.iso (tensorRight Q)
        (fun _ : I => SheafOfModules.unit (Spec R).ringCatSheaf) ≪≫
      Sigma.mapIso (fun _ => λ_ Q ≪≫ eQ.symm) ≪≫
      (PreservesCoproduct.iso (tilde.functor R) (fun _ : I => B)).symm
  exact (SheafOfModules.isQuasicoherent (Spec R).ringCatSheaf).prop_of_iso e.symm inferInstance

/-- On an affine scheme, `M^~ ⊗ Q` is quasi-coherent for every module `M` and every
quasi-coherent module `Q`: `M^~` is the cokernel of a map of free modules and `- ⊗ Q` preserves
cokernels. -/
theorem tilde_tensor_isQuasicoherent {R : CommRingCat.{u}} (A : ModuleCat.{u} R)
    (Q : (Spec R).Modules) [Q.IsQuasicoherent] :
    ((tensorRight Q).obj ((tilde.functor R).obj A)).IsQuasicoherent := by
  let P := presentationTilde (R := R) A Set.univ Submodule.span_univ _ (Submodule.span_eq _)
  let G : SheafOfModules.{u} (Spec R).ringCatSheaf ⥤ (Spec R).Modules :=
    (Scheme.Modules.sheafOfModulesEquivalence (Spec R)).inverse ⋙ tensorRight Q
  have : PreservesColimitsOfSize.{u, u} (tensorRight Q) :=
    (Adjunction.ofIsLeftAdjoint (tensorRight Q)).leftAdjoint_preservesColimits
  have : PreservesColimitsOfSize.{u, u}
      (Scheme.Modules.sheafOfModulesEquivalence (Spec R)).inverse :=
    (Scheme.Modules.sheafOfModulesEquivalence (Spec R)).symm.toAdjunction.leftAdjoint_preservesColimits
  have : PreservesColimitsOfSize.{u, u} G := comp_preservesColimits _ _
  have : G.Additive := preservesFiniteColimits_le_additiveFunctor _ _ G inferInstance
  let hc := CokernelCofork.mapIsColimit _ P.isColimit G
  let φ := (SheafOfModules.freeHomEquiv _).symm P.relations.s ≫ kernel.ι P.generators.π
  let e : G.obj ((tilde.functor R).obj A) ≅ cokernel (G.map φ) :=
    hc.coconePointUniqueUpToIso (colimit.isColimit _)
  have h₁ : (G.obj (SheafOfModules.free P.relations.I)).IsQuasicoherent :=
    free_tensor_isQuasicoherent P.relations.I Q
  have h₂ : (G.obj (SheafOfModules.free P.generators.I)).IsQuasicoherent :=
    free_tensor_isQuasicoherent P.generators.I Q
  exact (SheafOfModules.isQuasicoherent (Spec R).ringCatSheaf).prop_of_iso e.symm
    (Scheme.Modules.isQuasicoherent_cokernel (G.map φ))

/-- On an affine scheme, the tensor product of two quasi-coherent modules is quasi-coherent. -/
theorem spec_tensor_isQuasicoherent {R : CommRingCat.{u}} (P Q : (Spec R).Modules)
    [P.IsQuasicoherent] [Q.IsQuasicoherent] : (P ⊗ Q).IsQuasicoherent := by
  let A : ModuleCat.{u} R := (moduleSpecΓFunctor (R := R)).obj P
  let f : (tilde.functor R).obj A ⟶ P := Scheme.Modules.fromTildeΓ (R := R) P
  have hf : IsIso (C := (Spec R).Modules) f :=
    Scheme.Modules.isIso_fromTildeΓ_of_isQuasicoherent (R := R) P
  let eP : (tilde.functor R).obj A ≅ P := asIso (C := (Spec R).Modules) f
  exact (SheafOfModules.isQuasicoherent (Spec R).ringCatSheaf).prop_of_iso
    (whiskerRightIso eP Q) (tilde_tensor_isQuasicoherent A Q)

/-- Restriction along an open immersion commutes with the tensor product: restriction is pullback,
and pullback is monoidal. -/
def restrictTensorIso {X Y : Scheme.{u}} (f : X ⟶ Y) [IsOpenImmersion f] (M N : Y.Modules) :
    (M ⊗ N).restrict f ≅ M.restrict f ⊗ N.restrict f :=
  (Scheme.Modules.restrictFunctorIsoPullback f).app (M ⊗ N) ≪≫
    Scheme.Modules.pullbackTensorObjIso f M N ≪≫
    ((Scheme.Modules.restrictFunctorIsoPullback f).app M ⊗ᵢ
      (Scheme.Modules.restrictFunctorIsoPullback f).app N).symm

/-- The tensor product of two quasi-coherent modules on a scheme is quasi-coherent. Source:
Hartshorne, Algebraic Geometry (1977), Chapter II, Proposition 5.2(e) (on an affine scheme the
tensor product of the modules attached to `M` and `N` is the module attached to `M ⊗ N`), citation
not checked against the text. -/
theorem modulesTensorQuasicoherent_holds : ModulesTensorQuasicoherent.{u} := by
  intro X M N hM hN
  refine Scheme.Modules.isQuasicoherent_of_affineSpecRestrictions (M ⊗ N) fun U hU => ?_
  have := hM
  have := hN
  have : (M.restrict hU.fromSpec).IsQuasicoherent :=
    Scheme.Modules.isQuasicoherent_restrictFunctor hU.fromSpec M
  have : (N.restrict hU.fromSpec).IsQuasicoherent :=
    Scheme.Modules.isQuasicoherent_restrictFunctor hU.fromSpec N
  have h : (M.restrict hU.fromSpec ⊗ N.restrict hU.fromSpec).IsQuasicoherent :=
    spec_tensor_isQuasicoherent (M.restrict hU.fromSpec) (N.restrict hU.fromSpec)
  exact (SheafOfModules.isQuasicoherent (Spec Γ(X, U)).ringCatSheaf).prop_of_iso
    (restrictTensorIso hU.fromSpec M N).symm h

#print axioms free_tensor_isQuasicoherent
#print axioms tilde_tensor_isQuasicoherent
#print axioms modulesTensorQuasicoherent_holds

end HodgeLean.Foundations.Library.BaseChange.ModulesTensorQuasicoherence
