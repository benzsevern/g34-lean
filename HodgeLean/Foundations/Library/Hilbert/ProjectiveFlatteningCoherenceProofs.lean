module

public import HodgeLean.Foundations.Library.Hilbert.ProjectiveFlatteningDefs

import HodgeLean.Foundations.Library.BaseChange.LineCoherence
import HodgeLean.Foundations.Library.BaseChange.ProjectiveCoherentFiniteness
import HodgeLean.Foundations.Library.BaseChange.ProjectivePullbackSnd
import HodgeLean.Foundations.Library.BaseChange.ResidueFibreSections
import HodgeLean.Foundations.Library.Hilbert.HilbertCohomologyInputs
import HodgeLean.Foundations.Library.Hilbert.HilbertFibreIdentificationProofs
import HodgeLean.Foundations.Program.G32Native.PolynomialProjProjective
import HodgeLean.Foundations.Program.SchoenProjectiveBaseIso
import HodgeLean.Foundations.Program.SchoenSelectedGeometryProjectiveSubscheme
import HodgeLean.Ported.NYLL.SchemeTheory.Modules.FiniteType.FiniteTypeLocality
import HodgeLean.Ported.NYLL.SchemeTheory.Modules.FiniteType.FiniteTypeOfFiniteSections
import HodgeLean.Ported.NYLL.SchemeTheory.Modules.FiniteType.FiniteTypeSchemeRestriction
import HodgeLean.Ported.NYLL.SchemeTheory.Modules.Invertible.Invertible

@[expose] public section

noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open HodgeLean.Foundations.Algebraic
open HodgeLean.Foundations.Curves.Picard.Families (Product productMap)

namespace HodgeLean.Foundations.Library.Hilbert

namespace ProjectiveFlatteningCoherenceProofs

/-- If `M` has finitely many generating sections over the open `W`, then the pullback of `M`
along `f`, restricted to `f ⁻¹ᵁ W`, is of finite type: the generators are carried through the
slice equivalence and the pullback along `f ∣_ W`, which preserves colimits and the unit. -/
private theorem pullback_restrict_isFiniteType_of_generatingSections {X Y : Scheme.{0}}
    (f : X ⟶ Y) (M : Y.Modules) (W : Y.Opens) (σ : (M.over W).GeneratingSections)
    [σ.IsFiniteType] :
    (((Scheme.Modules.pullback f).obj M).restrict (f ⁻¹ᵁ W).ι).IsFiniteType := by
  let g : (f ⁻¹ᵁ W).toScheme ⟶ W.toScheme := f ∣_ W
  let N : SheafOfModules (f ⁻¹ᵁ W).toScheme.ringCatSheaf :=
    ((Scheme.Modules.pullback f).obj M).restrict (f ⁻¹ᵁ W).ι
  let Φ : SheafOfModules (Y.ringCatSheaf.over W) ⥤
      SheafOfModules (f ⁻¹ᵁ W).toScheme.ringCatSheaf :=
    (Scheme.Modules.overEquiv W).functor ⋙ Scheme.Modules.pullback g
  have : PreservesColimitsOfSize.{0, 0} Φ :=
    ((Scheme.Modules.overEquiv W).toAdjunction.comp
      (Scheme.Modules.pullbackPushforwardAdjunction g)).leftAdjoint_preservesColimits
  let η : SheafOfModules.unit (f ⁻¹ᵁ W).toScheme.ringCatSheaf ≅
      Φ.obj (SheafOfModules.unit (Y.ringCatSheaf.over W)) :=
    ((Scheme.Modules.pullback g).mapIso
        (TopologicalSpace.Opens.sheafOfModulesEquivOverUnit W Y.ringCatSheaf) ≪≫
      Scheme.Modules.pullbackUnitIso g).symm
  let e : Φ.obj (M.over W) ≅ N :=
    (Scheme.Modules.pullback g).mapIso ((Scheme.Modules.overFunctorEquiv W).app M) ≪≫
      (Scheme.Modules.pullback g).mapIso
        ((Scheme.Modules.restrictFunctorIsoPullback W.ι).app M) ≪≫
      (Scheme.Modules.pullbackComp g W.ι).app M ≪≫
      (Scheme.Modules.pullbackCongr (morphismRestrict_ι f W)).app M ≪≫
      ((Scheme.Modules.pullbackComp (f ⁻¹ᵁ W).ι f).app M).symm ≪≫
      ((Scheme.Modules.restrictFunctorIsoPullback (f ⁻¹ᵁ W).ι).app _).symm
  let G : N.GeneratingSections := (σ.map Φ η).ofEpi e.hom
  have hG : G.IsFiniteType := inferInstance
  change N.IsFiniteType
  exact ⟨G.localGeneratorsData, ⟨fun _ => ⟨inferInstanceAs (Finite σ.I)⟩⟩⟩

theorem pullback_isFiniteType_of_isQuasicoherent_aux {X Y : Scheme.{0}} (f : X ⟶ Y)
    (M : Y.Modules) [M.IsQuasicoherent] [M.IsFiniteType] :
    ((Scheme.Modules.pullback f).obj M).IsFiniteType := by
  obtain ⟨σ, hσ⟩ := SheafOfModules.IsFiniteType.exists_localGeneratorsData M
  have hcov : iSup σ.X = ⊤ := (Opens.coversTop_iff _ σ.X).mp σ.coversTop
  refine SheafOfModules.IsFiniteType.of_coversTop _ (fun i => f ⁻¹ᵁ σ.X i)
    ((Opens.coversTop_iff _ _).mpr (f.iSup_preimage_eq_top hcov)) fun i => ?_
  haveI := hσ.isFiniteType i
  exact Scheme.Modules.isFiniteType_over_of_restrict _ _
    (pullback_restrict_isFiniteType_of_generatingSections f M (σ.X i) (σ.generators i))

#print axioms pullback_isFiniteType_of_isQuasicoherent_aux

/-- The structure constant of the restricted morphism `p ∣_ U ≫ hU.isoSpec.hom`, followed by the
identification of `(p ⁻¹ᵁ U).ι ''ᵁ ⊤` with `p ⁻¹ᵁ U`, is `p.app U`. -/
private theorem restrict_constToPresheaf_top {X Y : Scheme.{0}} (p : X ⟶ Y) (U : Y.Opens)
    (hU : IsAffineOpen U) :
    (p ∣_ U ≫ hU.isoSpec.hom).constToPresheaf.app (Opposite.op ⊤) ≫
      ((p ⁻¹ᵁ U).ι.appIso ⊤).inv ≫
      X.presheaf.map (eqToHom (Scheme.Opens.ι_image_top (p ⁻¹ᵁ U)).symm).op = p.app U := by
  have h1 : ((p ⁻¹ᵁ U).ι.appIso ⊤).inv ≫
      X.presheaf.map (eqToHom (Scheme.Opens.ι_image_top (p ⁻¹ᵁ U)).symm).op =
      X.presheaf.map (eqToHom (Scheme.Opens.ι_image_top (p ⁻¹ᵁ U)).symm).op := by
    rw [Scheme.Opens.ι_appIso, Iso.refl_inv]
    exact Category.id_comp _
  have hk : (p ∣_ U ≫ hU.isoSpec.hom).constToPresheaf.app (Opposite.op ⊤) =
      U.topIso.inv ≫ (p ∣_ U).appTop := by
    change (Scheme.ΓSpecIso _).inv ≫ (p ∣_ U ≫ hU.isoSpec.hom).appLE ⊤ ⊤ le_top = _
    rw [show (p ∣_ U ≫ hU.isoSpec.hom).appLE ⊤ ⊤ le_top = (p ∣_ U ≫ hU.isoSpec.hom).appTop from
        Scheme.Hom.appLE_eq_app _, Scheme.Hom.comp_appTop, IsAffineOpen.isoSpec_hom_appTop,
      Category.assoc, Iso.inv_hom_id_assoc]
  have hc : (p ⁻¹ᵁ U).ι ''ᵁ ⊤ = p ⁻¹ᵁ (U.ι ''ᵁ ⊤) :=
    (Scheme.Opens.ι_image_top _).trans
      (congrArg (fun W => p ⁻¹ᵁ W) (Scheme.Opens.ι_image_top U).symm)
  have hq : ∀ {A B : (X.Opens)ᵒᵖ} (q₁ : Opposite.op (p ⁻¹ᵁ U) ⟶ A) (q₂ : A ⟶ B)
      (q₃ : B ⟶ Opposite.op (p ⁻¹ᵁ U)),
      p.app U ≫ X.presheaf.map q₁ ≫ X.presheaf.map q₂ ≫ X.presheaf.map q₃ = p.app U := by
    intro A B q₁ q₂ q₃
    rw [← CategoryTheory.Functor.map_comp, ← CategoryTheory.Functor.map_comp,
      show q₁ ≫ q₂ ≫ q₃ = 𝟙 _ from rfl, CategoryTheory.Functor.map_id, Category.comp_id]
  rw [h1, hk, morphismRestrict_appTop]
  change (Y.presheaf.map (eqToHom (Scheme.Opens.ι_image_top U)).op ≫
      (p.app (U.ι ''ᵁ ⊤) ≫ X.presheaf.map (eqToHom hc).op)) ≫
      X.presheaf.map (eqToHom (Scheme.Opens.ι_image_top (p ⁻¹ᵁ U)).symm).op = p.app U
  simp only [Category.assoc]
  rw [Scheme.Hom.naturality_assoc]
  exact hq _ _ _

/-- Over a locally Noetherian base, the direct image of a quasicoherent module of finite type
along a projective morphism has finite sections over every affine open: on `U` it is the
module of global sections of the restriction to `p ⁻¹ᵁ U`, which is projective over
`Spec Γ(Y, U)`. -/
private theorem pushforward_finite_sections_of_isProjective {X Y : Scheme.{0}}
    [IsLocallyNoetherian Y] (p : X ⟶ Y) [IsProjective p] (M : X.Modules) [M.IsQuasicoherent]
    [M.IsFiniteType] (U : Y.Opens) (hU : IsAffineOpen U) :
    Module.Finite Γ(Y, U) Γ((Scheme.Modules.pushforward p).obj M, U) := by
  letI : IsNoetherianRing Γ(Y, U) := IsLocallyNoetherian.component_noetherian ⟨U, hU⟩
  haveI : IsProjective (pullback.snd p U.ι) :=
    HodgeLean.Foundations.Library.BaseChange.projective_pullback_snd p U.ι
  have hg : p ∣_ U = (pullbackRestrictIsoRestrict p U).inv ≫ pullback.snd p U.ι := by
    rw [← pullbackRestrictIsoRestrict_hom_morphismRestrict, Iso.inv_hom_id_assoc]
  haveI : IsProjective (p ∣_ U) := by
    rw [hg]
    exact HodgeLean.Foundations.Program.s0_projective_comp_closedImmersion _ _
  haveI : IsProjective (p ∣_ U ≫ hU.isoSpec.hom) :=
    HodgeLean.Foundations.Program.s2_projective_comp_base_iso (p ∣_ U) hU.isoSpec.hom
  let V := p ⁻¹ᵁ U
  let M' : V.toScheme.Modules := M.restrict V.ι
  haveI : M'.IsQuasicoherent := by
    change (SheafOfModules.isQuasicoherent V.toScheme.ringCatSheaf) _
    exact (SheafOfModules.isQuasicoherent V.toScheme.ringCatSheaf).prop_of_iso
      ((Scheme.Modules.restrictFunctorIsoPullback V.ι).app M).symm
      (HilbertFibreIdentificationProofs.pullback_isQuasicoherent V.ι M)
  haveI : M'.IsFiniteType := Scheme.Modules.isFiniteType_restrictFunctor V.ι M inferInstance
  have hfin : Module.Finite Γ(Y, U)
      (Scheme.Modules.sectionModuleOverBase (p ∣_ U ≫ hU.isoSpec.hom) M' ⊤) :=
    Scheme.Modules.projective_finite_globalSections (p ∣_ U ≫ hU.isoSpec.hom) M'
  have hc := restrict_constToPresheaf_top p U hU
  let i : V ⟶ V.ι ''ᵁ ⊤ := eqToHom (Scheme.Opens.ι_image_top V).symm
  let l : Scheme.Modules.sectionModuleOverBase (p ∣_ U ≫ hU.isoSpec.hom) M' ⊤ →ₗ[Γ(Y, U)]
      Γ((Scheme.Modules.pushforward p).obj M, U) :=
    { toFun := fun x => M.presheaf.map i.op (show Γ(M, V.ι ''ᵁ ⊤) from x)
      map_add' := fun x y => map_add (M.presheaf.map i.op).hom
        (show Γ(M, V.ι ''ᵁ ⊤) from x) (show Γ(M, V.ι ''ᵁ ⊤) from y)
      map_smul' := fun r x => by
        change M.presheaf.map i.op
            ((V.ι.appIso ⊤).inv.hom
                (((p ∣_ U ≫ hU.isoSpec.hom).constToPresheaf.app (Opposite.op ⊤)).hom r) •
              (show Γ(M, V.ι ''ᵁ ⊤) from x)) =
          (p.app U).hom r • M.presheaf.map i.op (show Γ(M, V.ι ''ᵁ ⊤) from x)
        rw [Scheme.Modules.map_smul]
        congr 1
        exact congrArg (fun k : Γ(Y, U) ⟶ Γ(X, V) => k.hom r) hc }
  have hl : Function.Surjective l := fun y =>
    (ConcreteCategory.bijective_of_isIso (M.presheaf.map i.op)).2 y
  exact Module.Finite.of_surjective l hl

/-- Over a locally Noetherian base, the direct image of a quasicoherent module of finite type
along a projective morphism is of finite type. -/
private theorem pushforward_isFiniteType_of_isProjective {X Y : Scheme.{0}}
    [IsLocallyNoetherian Y] (p : X ⟶ Y) [IsProjective p] (M : X.Modules) [M.IsQuasicoherent]
    [M.IsFiniteType] : ((Scheme.Modules.pushforward p).obj M).IsFiniteType := by
  haveI : IsProper p := IsProjective.isProper
  haveI := Scheme.Modules.pushforward_isQuasicoherent_of_qcqs p M
  exact Scheme.Modules.isFiniteType_of_finite_affine_sections _
    (pushforward_finite_sections_of_isProjective p M)

theorem projectiveFlatteningSections_coherent_aux (n : ℕ)
    {S : Over (Spec ↧ℂ)} [IsLocallyNoetherian S.left]
    (J : (Product (degreeProjectiveSpace n) S).IdealSheafData) (d : ℕ) :
    (projectiveFlatteningSections n J d).IsQuasicoherent ∧
      (projectiveFlatteningSections n J d).IsFiniteType := by
  let p := J.subschemeι ≫ pullback.snd (degreeProjectiveSpace n).hom S.hom
  let j := J.subschemeι ≫ pullback.fst (degreeProjectiveSpace n).hom S.hom
  let L := (Scheme.Modules.pullback j).obj (projectiveDegreeTwist n d)
  haveI : IsProjective (degreeProjectiveSpace n).hom :=
    HodgeLean.Foundations.Program.g32l4_polynomialProj_isProjective ℂ n
  haveI : IsProjective (pullback.snd (degreeProjectiveSpace n).hom S.hom) :=
    HodgeLean.Foundations.Library.BaseChange.projective_pullback_snd _ _
  haveI : IsProjective p :=
    HodgeLean.Foundations.Program.s0_projective_comp_closedImmersion J.subschemeι _
  haveI : IsProper p := IsProjective.isProper
  have hL : L.IsInvertible :=
    (HilbertCohomologyInputsProofs.isInvertible_tensorPow
      (ProjSpace.isInvertible_twistingSheaf ℂ n) d).pullback j
  let line : HodgeLean.Foundations.Curves.Picard.LineBundles.Line J.subscheme := {
    module := L
    trivial := fun x => by
      obtain ⟨U, hx, ⟨e⟩⟩ := hL.exists_trivialization x
      exact ⟨U, hx, ⟨(Scheme.Modules.restrictFunctorIsoPullback U.ι).app L ≪≫ e⟩⟩ }
  haveI : L.IsQuasicoherent := line.isQuasicoherent
  haveI : L.IsFiniteType := line.isFiniteType
  exact ⟨Scheme.Modules.pushforward_isQuasicoherent_of_qcqs p L,
    pushforward_isFiniteType_of_isProjective p L⟩

#print axioms projectiveFlatteningSections_coherent_aux

end ProjectiveFlatteningCoherenceProofs

end HodgeLean.Foundations.Library.Hilbert
