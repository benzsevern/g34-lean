module

public import HodgeLean.Foundations.Library.BaseChange.KoszulSplittingStepsDefs
public import HodgeLean.Ported.NYLL.SchemeTheory.Modules.LocalMorphisms
public import HodgeLean.Ported.NYLL.SchemeTheory.Modules.Tensor.PullbackMonoidal
public import Mathlib.Algebra.Homology.ShortComplex.ExactFunctor

/-! # Locally split short exact sequences under pullback and tensor product

`locallySplitPullbackTensor_holds`: the image of a short exact sequence `T` of modules on `Y`
under `j^*` followed by `M ⊗ -` is short exact when `T` splits on an open neighbourhood of every
point. The functor `j^* ⋙ (M ⊗ -)` is a composite of left adjoints, so it preserves finite colimits;
this gives exactness in the middle and the epimorphism on the right. The monomorphism on the left
is local (`mono_of_forall_exists_mono_pullback_map`, from injectivity on sections and the sheaf
condition); on the preimage `j⁻¹ U` of a splitting open `U`, restriction commutes with `j^*` and
with `M ⊗ -` (`pullbackComp`, `morphismRestrict_ι`, `Functor.Monoidal.commTensorLeft`), so the
restricted map is the image of the split monomorphism `T.f|_U` under a functor.
-/

@[expose] public section

noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory
open Opposite TopologicalSpace
open HodgeLean.Foundations.Library.BaseChange.KoszulSplittingSteps (LocallySplitPullbackTensor)

namespace HodgeLean.Foundations.Library.BaseChange.KoszulPullbackTensorExact

universe u v₁ v₂ u₁ u₂

/-- A morphism whose image under one functor is a monomorphism has a monomorphism as image under
every naturally isomorphic functor. -/
theorem mono_map_of_natIso {C : Type u₁} {D : Type u₂} [Category.{v₁} C] [Category.{v₂} D]
    {F F' : C ⥤ D} (β : F ≅ F') {A B : C} (f : A ⟶ B) (h : Mono (F'.map f)) :
    Mono (F.map f) := by
  rw [← NatIso.naturality_2 β f]
  infer_instance

/-- A morphism of modules commutes with restriction of sections. -/
theorem app_presheaf_map {X : Scheme.{u}} {M N : X.Modules} (φ : M ⟶ N) {U V : X.Opens}
    (hVU : V ≤ U) (m : Γ(M, U)) :
    φ.app V (M.presheaf.map (homOfLE hVU).op m) =
      N.presheaf.map (homOfLE hVU).op (φ.app U m) :=
  congrArg (fun a : Γ(M, U) ⟶ Γ(N, V) => a.hom m)
    (φ.mapPresheaf.naturality (homOfLE hVU).op)

/-- If the pullback of a morphism of modules to an open `U` is a monomorphism, the morphism is
injective on sections over every open contained in `U`. -/
theorem app_injective_of_mono_pullback_ι {X : Scheme.{u}} {M N : X.Modules} (φ : M ⟶ N)
    (U : X.Opens) (hU : Mono ((Scheme.Modules.pullback U.ι).map φ)) (W : X.Opens)
    (hWU : W ≤ U) : Function.Injective (φ.app W) := by
  have h1 : Mono ((Scheme.Modules.restrictFunctor U.ι).map φ) :=
    mono_map_of_natIso (Scheme.Modules.restrictFunctorIsoPullback U.ι) φ hU
  have h2 := (Scheme.Modules.Hom.mono_iff_injective _).1 h1 (U.ι ⁻¹ᵁ W)
  have h3 : Function.Injective (φ.app (U.ι ''ᵁ (U.ι ⁻¹ᵁ W))) := h2
  have e : U.ι ''ᵁ (U.ι ⁻¹ᵁ W) = W := by
    rw [Scheme.Hom.image_preimage_eq_opensRange_inf, Scheme.Opens.opensRange_ι,
      inf_eq_right.2 hWU]
  rw [← e]
  exact h3

/-- A morphism of modules whose pullback to an open neighbourhood of every point is a monomorphism
is a monomorphism. Source: Stacks Project (2026), §17.3 (injectivity of a map of sheaves is local),
citation not checked against the text. -/
theorem mono_of_forall_exists_mono_pullback_map {X : Scheme.{u}} {M N : X.Modules} (φ : M ⟶ N)
    (h : ∀ x : X, ∃ U : X.Opens, x ∈ U ∧ Mono ((Scheme.Modules.pullback U.ι).map φ)) :
    Mono φ := by
  choose U hxU hU using h
  refine (Scheme.Modules.Hom.mono_iff_injective φ).2 ?_
  intro W s t hst
  let F : TopCat.Sheaf AddCommGrpCat.{u} X := ⟨M.presheaf, M.isSheaf⟩
  let V : W → X.Opens := fun x => W ⊓ U x.1
  refine F.eq_of_locally_eq' V W (fun x => homOfLE inf_le_left)
    (fun x hx => Opens.mem_iSup.2 ⟨⟨x, hx⟩, hx, hxU x⟩) s t fun x => ?_
  apply app_injective_of_mono_pullback_ι φ (U x.1) (hU x.1) (W ⊓ U x.1) inf_le_right
  exact (app_presheaf_map φ (inf_le_left : W ⊓ U x.1 ≤ W) s).trans
    ((congrArg (fun a => N.presheaf.map (homOfLE (inf_le_left : W ⊓ U x.1 ≤ W)).op a) hst).trans
      (app_presheaf_map φ (inf_le_left : W ⊓ U x.1 ≤ W) t).symm)

/-- On the preimage `j⁻¹ U` of an open `U` on which `g` becomes a split monomorphism, the map
`M ⊗ j^* g` becomes a monomorphism: restriction to `j⁻¹ U` commutes with `j^*` and with `M ⊗ -`. -/
theorem mono_pullback_preimage_whiskerLeft {X Y : Scheme.{u}} (j : X ⟶ Y) (M : X.Modules)
    {A B : Y.Modules} (g : A ⟶ B) (U : Y.Opens)
    (r : SplitMono ((Scheme.Modules.pullback U.ι).map g)) :
    Mono ((Scheme.Modules.pullback (j ⁻¹ᵁ U).ι).map (M ◁ (Scheme.Modules.pullback j).map g)) := by
  have : IsSplitMono ((Scheme.Modules.pullback U.ι).map g) := IsSplitMono.mk' r
  let H := Scheme.Modules.pullback (j ∣_ U) ⋙
    tensorLeft ((Scheme.Modules.pullback (j ⁻¹ᵁ U).ι).obj M)
  let α : Scheme.Modules.pullback j ⋙ Scheme.Modules.pullback (j ⁻¹ᵁ U).ι ≅
      Scheme.Modules.pullback U.ι ⋙ Scheme.Modules.pullback (j ∣_ U) :=
    Scheme.Modules.pullbackComp (j ⁻¹ᵁ U).ι j ≪≫
      Scheme.Modules.pullbackCongr (morphismRestrict_ι j U).symm ≪≫
      (Scheme.Modules.pullbackComp (j ∣_ U) U.ι).symm
  let β : (Scheme.Modules.pullback j ⋙ tensorLeft M) ⋙ Scheme.Modules.pullback (j ⁻¹ᵁ U).ι ≅
      Scheme.Modules.pullback U.ι ⋙ H :=
    Functor.associator _ _ _ ≪≫
      Functor.isoWhiskerLeft (Scheme.Modules.pullback j)
        (Functor.Monoidal.commTensorLeft (Scheme.Modules.pullback (j ⁻¹ᵁ U).ι) M).symm ≪≫
      (Functor.associator _ _ _).symm ≪≫
      Functor.isoWhiskerRight α (tensorLeft ((Scheme.Modules.pullback (j ⁻¹ᵁ U).ι).obj M)) ≪≫
      Functor.associator _ _ _
  have hH : Mono ((Scheme.Modules.pullback U.ι ⋙ H).map g) :=
    show Mono (H.map ((Scheme.Modules.pullback U.ι).map g)) from inferInstance
  exact mono_map_of_natIso β g hH

/-- A short exact sequence of modules that splits on an open neighbourhood of every point stays
short exact after pullback along any morphism of schemes and tensor product with any module. Source:
Stacks Project (2026), §17.3 (exactness of a sequence of modules is local) and §17.13, §17.16
(pullback and tensor product of modules commute with restriction to opens), citation not checked
against the text. -/
theorem locallySplitPullbackTensor_holds : LocallySplitPullbackTensor.{u} := by
  intro X Y j M T hT hsplit
  let G : Y.Modules ⥤ X.Modules := Scheme.Modules.pullback j ⋙ tensorLeft M
  have hcolim : PreservesFiniteColimits G := inferInstance
  have : G.Additive := preservesFiniteColimits_le_additiveFunctor _ _ G hcolim
  obtain ⟨hex, hepi⟩ :=
    (Functor.preservesFiniteColimits_iff_forall_exact_map_and_epi G).1 hcolim T hT
  have hmono : Mono (G.map T.f) := by
    refine mono_of_forall_exists_mono_pullback_map _ fun x => ?_
    obtain ⟨U, hxU, ⟨s⟩⟩ := hsplit (j x)
    exact ⟨j ⁻¹ᵁ U, hxU, mono_pullback_preimage_whiskerLeft j M T.f U ⟨s.r, s.f_r⟩⟩
  exact ⟨T.map G, ShortComplex.ShortExact.mk' hex hmono hepi,
    ⟨Iso.refl _⟩, ⟨Iso.refl _⟩, ⟨Iso.refl _⟩⟩

#print axioms mono_of_forall_exists_mono_pullback_map
#print axioms mono_pullback_preimage_whiskerLeft
#print axioms locallySplitPullbackTensor_holds

end HodgeLean.Foundations.Library.BaseChange.KoszulPullbackTensorExact
