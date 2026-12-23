module

public import HodgeLean.Foundations.Library.Hilbert.ProjectiveFieldTransfer
public import HodgeLean.Foundations.Library.Hilbert.ProjectiveFiniteCoefficients
public import HodgeLean.Foundations.Library.Hilbert.ComplexFieldRegularity
public import HodgeLean.Foundations.Library.BaseChange.ClosedImmersionKernelFlatBaseChange
public import HodgeLean.Foundations.Library.BaseChange.LineCoherence
public import HodgeLean.Foundations.Library.Hilbert.HilbertFibreIdentification
public import HodgeLean.Ported.NYLL.SchemeTheory.ProjectiveSpace.TwistingSheafFiniteType

import HodgeLean.Foundations.Library.BaseChange.AffinePushforwardLocalization
import HodgeLean.Foundations.Library.BaseChange.AffineSectionBaseChangeChecks
import HodgeLean.Foundations.Library.BaseChange.OrderedAffineCoverComparison
import HodgeLean.Foundations.Library.BaseChange.ProjectiveFibreHSuccVanishing
import HodgeLean.Foundations.Library.Curves.Picard.LineBundles.UnitPullback
import HodgeLean.Ported.NYLL.SchemeTheory.Modules.Quasicoherent.QuasicoherentKernelGlobal

/-! # Fieldwise input to the geometric Hilbert family adapter

The same degree serves on both legs of a finite-coefficient model.
-/

@[expose] public section

noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits MvPolynomial ProjSpaceCech
open HodgeLean.Foundations.Algebraic
open AlgebraicGeometry.Scheme.Modules
open HodgeLean.Foundations.Curves.Picard.LineBundles
  (unit unit_isQuasicoherent pullbackUnit pullbackUnit_adjunct pushforwardUnit_section)
open HodgeLean.Foundations.Library.BaseChange.ClosedImmersionKernelFlatBaseChange
  (closedImmersion_unit_kernel_flatBaseChange)

open scoped TensorProduct

namespace HodgeLean.Foundations.Library.Hilbert.ProjectiveFieldTransferChecks

attribute [local instance] MvPolynomial.gradedAlgebra

/-- The twisted quotient pushed to the ambient projective space.
Source: Nitsure, Construction of Hilbert and Quot Schemes, §5, checked against source. -/
def quotient (K : Type) [Field K] {n : ℕ}
    (J : (Proj (homogeneousSubmodule (Fin (n + 1)) K)).IdealSheafData) (d : ℕ) :=
  (pushforward J.subschemeι).obj
    ((Scheme.Modules.pullback J.subschemeι).obj ((ProjSpace.twistingSheaf K n).tensorPow d))

/-- The twisted restriction kernel on the ambient projective space.
Source: Nitsure, Construction of Hilbert and Quot Schemes, §5, checked against source. -/
def restrictionKernel (K : Type) [Field K] {n : ℕ}
    (J : (Proj (homogeneousSubmodule (Fin (n + 1)) K)).IdealSheafData) (d : ℕ) :=
  kernel ((pullbackPushforwardAdjunction J.subschemeι).unit.app
    ((ProjSpace.twistingSheaf K n).tensorPow d))

/-- The section rank of the twisted quotient.
Source: Stacks Project, Lemma 30.5.2, checked against source. -/
def quotientRank (K : Type) [Field K] {n : ℕ}
    (J : (Proj (homogeneousSubmodule (Fin (n + 1)) K)).IdealSheafData) (d : ℕ) : ℕ :=
  Module.finrank Γ(Spec (.of K), ⊤) Γ((pushforward (ProjSpace.π K n)).obj (quotient K J d), ⊤)

/-- The geometric polynomial test with an eventual section-rank threshold.
Source: Nitsure, Construction of Hilbert and Quot Schemes, §2, checked against source. -/
def EventualRank (K : Type) [Field K] {n : ℕ}
    (J : (Proj (homogeneousSubmodule (Fin (n + 1)) K)).IdealSheafData) (P : Polynomial ℚ) : Prop :=
  ∃ b : ℕ, ∀ d ≥ b, (quotientRank K J d : ℚ) = P.eval (d : ℚ)

/-- The fieldwise output at one degree.
Source: Nitsure, Construction of Hilbert and Quot Schemes, §5, checked against source. -/
def DegreeBoundAt (K : Type) [Field K] {n : ℕ}
    (J : (Proj (homogeneousSubmodule (Fin (n + 1)) K)).IdealSheafData)
    (P : Polynomial ℚ) (d : ℕ) : Prop :=
  let p := ProjSpace.π K n
  Epi ((pullbackPushforwardAdjunction p).counit.app (restrictionKernel K J d)) ∧
    (∀ (C : (Proj (homogeneousSubmodule (Fin (n + 1)) K)).OrderedAffineCover) (i : ℕ),
      Subsingleton ((toOModulePresheaf p (restrictionKernel K J d)).HSucc C i) ∧
      Subsingleton ((toOModulePresheaf p (quotient K J d)).HSucc C i)) ∧
    quotientRank K J d = ⌊P.eval (d : ℚ)⌋₊

example {n : ℕ} (J : (degreeProjectiveSpace n).left.IdealSheafData) (P : Polynomial ℚ) (d : ℕ) :
    DegreeBoundAt ℂ J P d ↔ ComplexProjDegreeBoundAt P J d := Iff.rfl

private theorem fieldPointUnitRank (K : Type) [Field K] :
    Module.finrank Γ(Spec (.of K), ⊤) Γ((pushforward (𝟙 (Spec (.of K)))).obj
      (unit (Spec (.of K))), ⊤) = 1 := by
  let X := Spec (.of K)
  let e := (Scheme.Modules.pushforwardId X).app (unit X)
  let E := SheafOfModules.evaluation X.ringCatSheaf (Opposite.op ⊤)
  let f := (E.mapIso e).hom.hom
  have hf : Function.Bijective f := ConcreteCategory.bijective_of_isIso (E.mapIso e).hom
  have he : Module.finrank Γ(X, ⊤) Γ((pushforward (𝟙 X)).obj (unit X), ⊤) =
      Module.finrank Γ(X, ⊤) Γ(X, ⊤) := (LinearEquiv.ofBijective f hf).finrank_eq
  let ρ := (Scheme.ΓSpecIso (.of K)).commRingCatIsoToRingEquiv
  have hr : Module.finrank Γ(X, ⊤) Γ(X, ⊤) = Module.finrank K K :=
    congrArg Cardinal.toNat (rank_eq_of_equiv_equiv _ ρ.toAddEquiv ρ.bijective
      (fun r x => ρ.map_mul r x))
  exact he.trans (hr.trans (Module.finrank_self K))

-- Both literal section-ring ranks are computed independently at the field points.
example :
    let rankK := Module.finrank Γ(Spec (.of ℚ), ⊤)
      Γ((pushforward (𝟙 (Spec (.of ℚ)))).obj (unit (Spec (.of ℚ))), ⊤)
    let rankL := Module.finrank Γ(Spec (.of ℂ), ⊤)
      Γ((pushforward (𝟙 (Spec (.of ℂ)))).obj (unit (Spec (.of ℂ))), ⊤)
    rankK = rankL ∧ rankK = 1 ∧ rankL = 1 := by
  dsimp only
  let h := Spec.map (CommRingCat.ofHom (algebraMap ℚ ℂ))
  letI := unit_isQuasicoherent (Spec (.of ℚ))
  exact ⟨globalSectionRank_fieldExtension _ _ h
    (HodgeLean.Foundations.Library.BaseChange.AffineSectionBaseChangeChecks.specFieldExtension_isPullback ℚ ℂ)
    (unit (Spec (.of ℚ))) (unit (Spec (.of ℂ))) (pullbackUnit h),
    fieldPointUnitRank ℚ, fieldPointUnitRank ℂ⟩

-- On the tensor of the two units, both sides of the square act by doubling.
example :
    let X := Spec (.of ℚ)
    let Y := Spec (.of ℂ)
    let h := Spec.map (CommRingCat.ofHom (algebraMap ℚ ℂ))
    let H := HodgeLean.Foundations.Library.BaseChange.AffineSectionBaseChangeChecks.specFieldExtension_isPullback ℚ ℂ
    let M := unit X
    let φ : M ⟶ M := 𝟙 M + 𝟙 M
    let f := (toOModulePresheafHom (𝟙 X) φ).app ⊤
    let F := (toOModulePresheafHom (𝟙 Y) ((Scheme.Modules.pullback h).map φ)).app (h ⁻¹ᵁ ⊤)
    let c := geometricSectionComparison (𝟙 X) (𝟙 Y) h H.w M ⊤
    let s : sectionModuleOverBase (𝟙 X) M ⊤ := (1 : Γ(X, ⊤))
    let t := (1 : ℂ) ⊗ₜ[ℚ] s
    let eval (z : sectionModuleOverBase (𝟙 Y) ((Scheme.Modules.pullback h).obj M) (h ⁻¹ᵁ ⊤)) :
        ℂ :=
      (Scheme.ΓSpecIso (.of ℂ)).hom
        (Y.presheaf.map (homOfLE (le_of_eq (Scheme.Hom.preimage_top h).symm)).op
          ((pullbackUnit h).hom.app (h ⁻¹ᵁ ⊤) z))
    F.comp c = c.comp (f.baseChange ℂ) ∧
      eval (F (c t)) = 2 ∧ eval (c ((f.baseChange ℂ) t)) = 2 := by
  intro X Y h H M φ f F c s t eval
  let P := Scheme.Modules.pullback h
  let V := h ⁻¹ᵁ (⊤ : X.Opens)
  have hF (z : sectionModuleOverBase (𝟙 Y) (P.obj M) V) : F z = z + z := by
    have hi : P.map (𝟙 M) = 𝟙 (P.obj M) := P.map_id M
    have hφ : P.map (𝟙 M + 𝟙 M) = 𝟙 (P.obj M) + 𝟙 (P.obj M) :=
      (Functor.map_add P).trans (congrArg₂ (· + ·) hi hi)
    exact congrArg (fun ψ : P.obj M ⟶ P.obj M => ψ.app V z) hφ
  have hf : f s = s + s := rfl
  let ev : sectionModuleOverBase (𝟙 Y) (P.obj M) V →+ ℂ :=
    (Scheme.ΓSpecIso (.of ℂ)).hom.hom.toAddMonoidHom.comp
      ((Y.presheaf.map (homOfLE (le_of_eq (Scheme.Hom.preimage_top h).symm)).op).hom.toAddMonoidHom.comp
        ((pullbackUnit h).hom.app V).hom)
  have hc : ev (c t) = 1 := by
    change ev (geometricSectionComparison (𝟙 X) (𝟙 Y) h H.w M ⊤
      ((1 : ℂ) ⊗ₜ[ℚ] s)) = _
    rw [geometricSectionComparison_tmul, one_smul]
    have hu := pullbackUnit_adjunct h
    rw [Adjunction.homEquiv_unit] at hu
    have happ := congrArg (fun k : M ⟶ (pushforward h).obj (unit Y) => k.app ⊤ s) hu
    change (pullbackUnit h).hom.app V
      (((pullbackPushforwardAdjunction h).unit.app M).app ⊤ s) = _ at happ
    change (Scheme.ΓSpecIso (.of ℂ)).hom
      (Y.presheaf.map (homOfLE (le_of_eq (Scheme.Hom.preimage_top h).symm)).op
        ((pullbackUnit h).hom.app V (((pullbackPushforwardAdjunction h).unit.app M).app ⊤ s))) = _
    rw [happ, pushforwardUnit_section]
    change (Scheme.ΓSpecIso (.of ℂ)).hom
      (Y.presheaf.map (homOfLE (le_of_eq (Scheme.Hom.preimage_top h).symm)).op
        (h.app ⊤ (1 : Γ(X, ⊤)))) = _
    simp only [map_one]
  have ht : c ((f.baseChange ℂ) t) = c t + c t := by
    have hb : (f.baseChange ℂ) t = (1 : ℂ) ⊗ₜ[ℚ] f s :=
      LinearMap.baseChange_tmul (A := ℂ) f 1 s
    have ha : (1 : ℂ) ⊗ₜ[ℚ] f s = t + t :=
      (congrArg (fun z => (1 : ℂ) ⊗ₜ[ℚ] z) hf).trans (TensorProduct.tmul_add 1 s s)
    exact (congrArg c (hb.trans ha)).trans (c.map_add t t)
  refine ⟨geometricSections_fieldExtension_naturality (𝟙 X) (𝟙 Y) h H φ ⊤, ?_⟩
  change ev (F (c t)) = 2 ∧ ev (c ((f.baseChange ℂ) t)) = 2
  rw [hF, ht, map_add, hc]
  exact ⟨one_add_one_eq_two, one_add_one_eq_two⟩

-- The nonzero class of the glued negative-square twist persists at i = 0.
example :
    let M := glueOfCocycle ((ProjSpace.twistingCocycle ℚ 1).mul
      (ProjSpace.twistingCocycle ℚ 1)).reversed
    let N := (Scheme.Modules.pullback (ProjSpace.map ℚ ℂ 1)).obj M
    (¬ Subsingleton ((toOModulePresheaf (ProjSpace.π ℚ 1) M).HSucc
      (ProjSpace.stdCover ℚ 1) 0)) ∧
    (¬ Subsingleton ((toOModulePresheaf (ProjSpace.π ℂ 1) N).HSucc
      (ProjSpace.stdCover ℂ 1) 0)) := by
  intro M N
  let c := ((ProjSpace.twistingCocycle ℚ 1).mul (ProjSpace.twistingCocycle ℚ 1)).reversed
  let L : HodgeLean.Foundations.Curves.Picard.LineBundles.Line _ :=
    ⟨M, fun x => by
      have hx : x ∈ ⨆ j, ProjSpace.twistingCover ℚ 1 j := by
        rw [ProjSpace.iSup_twistingCover]
        trivial
      obtain ⟨j, hj⟩ := TopologicalSpace.Opens.mem_iSup.mp hx
      let U := ProjSpace.twistingCover ℚ 1 j
      obtain ⟨e⟩ := (isFrameOn_glueFrame c j).nonempty_pullback_iso_unit U le_rfl le_rfl
      exact ⟨U, hj, ⟨(restrictFunctorIsoPullback U.ι).app M ≪≫ e⟩⟩⟩
  letI : M.IsQuasicoherent := L.isQuasicoherent
  letI : N.IsQuasicoherent :=
    HilbertFibreIdentificationProofs.pullback_isQuasicoherent (ProjSpace.map ℚ ℂ 1) M
  have comparison := cechHSucc_vanishes_fieldExtension_iff _ _ _
    (ProjSpace.coefficientExtension_isPullback ℚ ℂ 1) M N (Iso.refl _)
    (ProjSpace.stdCover ℚ 1) 0
  refine ⟨projectiveLine_twistNegTwo_HSucc_zero_not_subsingleton, fun h => ?_⟩
  apply projectiveLine_twistNegTwo_HSucc_zero_not_subsingleton
  apply comparison.mpr _ (ProjSpace.stdCover ℚ 1)
  intro C
  obtain ⟨e⟩ := orderedAffineCover_positive_cohomology_equiv (ProjSpace.π ℂ 1) N
    (ProjSpace.stdCover ℂ 1) C 0
  letI := h
  exact e.symm.toEquiv.subsingleton

private theorem boundComparison {K L : Type} [Field K] [Field L] [Algebra K L]
    {n d : ℕ} (J : (Proj (homogeneousSubmodule (Fin (n + 1)) K)).IdealSheafData)
    (P : Polynomial ℚ) [(quotient K J d).IsQuasicoherent] [(restrictionKernel K J d).IsQuasicoherent]
    (eF : (Scheme.Modules.pullback (ProjSpace.map K L n)).obj (quotient K J d) ≅
      quotient L (J.comap (ProjSpace.map K L n)) d)
    (eG : (Scheme.Modules.pullback (ProjSpace.map K L n)).obj (restrictionKernel K J d) ≅
      restrictionKernel L (J.comap (ProjSpace.map K L n)) d) :
    quotientRank K J d = quotientRank L (J.comap (ProjSpace.map K L n)) d ∧
      (DegreeBoundAt K J P d ↔ DegreeBoundAt L (J.comap (ProjSpace.map K L n)) P d) := by
  let H := ProjSpace.coefficientExtension_isPullback K L n
  have hr := globalSectionRank_fieldExtension _ _ _ H _ _ eF
  have he := relativeCounit_epi_fieldExtension_iff _ _ _ H _ _ eG
  have hg := cechHSucc_vanishes_fieldExtension_iff _ _ _ H _ _ eG (ProjSpace.stdCover K n)
  have hf := cechHSucc_vanishes_fieldExtension_iff _ _ _ H _ _ eF (ProjSpace.stdCover K n)
  refine ⟨hr, ?_⟩
  unfold DegreeBoundAt
  dsimp only
  constructor
  · rintro ⟨hE, hC, hR⟩
    exact ⟨he.mp hE, fun C i => ⟨(hg i).mp (fun C' => (hC C' i).1) C,
      (hf i).mp (fun C' => (hC C' i).2) C⟩, hr.symm.trans hR⟩
  · rintro ⟨hE, hC, hR⟩
    exact ⟨he.mpr hE, fun C i => ⟨(hg i).mpr (fun C' => (hC C' i).1) C,
      (hf i).mpr (fun C' => (hC C' i).2) C⟩, hr.trans hR⟩

private theorem projectiveComparison {K L : Type} [Field K] [Field L] [Algebra K L]
    {n : ℕ} (J : (Proj (homogeneousSubmodule (Fin (n + 1)) K)).IdealSheafData)
    (P : Polynomial ℚ) :
    (EventualRank K J P ↔ EventualRank L (J.comap (ProjSpace.map K L n)) P) ∧
      ∀ d, DegreeBoundAt K J P d ↔ DegreeBoundAt L (J.comap (ProjSpace.map K L n)) P d := by
  let a := ProjSpace.map K L n
  let X := Proj (homogeneousSubmodule (Fin (n + 1)) K)
  let JL := J.comap a
  let c := Scheme.IdealSheafData.subschemeMap JL J a (J.le_map_comap a)
  have hJ : IsPullback JL.subschemeι c a J.subschemeι :=
    isPullback_of_isClosedImmersion _ _ _ _
      (Scheme.IdealSheafData.subschemeMap_subschemeι _ _ _ _).symm
      (by rw [Scheme.IdealSheafData.ker_subschemeι, Scheme.IdealSheafData.ker_subschemeι])
  have hflat : Flat a :=
    MorphismProperty.of_isPullback (P := @Flat)
      (ProjSpace.coefficientExtension_isPullback K L n).flip
      (Flat.SpecMap_iff.mpr (RingHom.flat_algebraMap_iff.mpr inferInstance))
  have h d : quotientRank K J d = quotientRank L JL d ∧
      (DegreeBoundAt K J P d ↔ DegreeBoundAt L JL P d) := by
    let M := (ProjSpace.twistingSheaf K n).tensorPow d
    let ML := (ProjSpace.twistingSheaf L n).tensorPow d
    letI : (unit X).IsQuasicoherent := unit_isQuasicoherent X
    letI hM : M.IsQuasicoherent :=
      (SheafOfModules.isQuasicoherent X.ringCatSheaf).prop_of_iso
        ((Scheme.Modules.sheafOfModulesEquivalence X).functor.mapIso
          (MonoidalCategory.leftUnitor M))
        (ProjSpace.isQuasicoherent_tensor_twistingSheaf K n (unit X) d)
    letI : ((Scheme.Modules.pullback J.subschemeι).obj M).IsQuasicoherent :=
      HilbertFibreIdentificationProofs.pullback_isQuasicoherent J.subschemeι M
    letI hQ : (quotient K J d).IsQuasicoherent := isQuasicoherent_affinePushforward J.subschemeι _
    letI : (restrictionKernel K J d).IsQuasicoherent :=
      @isQuasicoherent_kernel X M (quotient K J d) hM hQ
        ((pullbackPushforwardAdjunction J.subschemeι).unit.app M)
    obtain ⟨t⟩ := projectiveTwist_coefficientExtension K L n d
    obtain ⟨eF, _⟩ := affineRestriction_pullback_iso J.subschemeι JL.subschemeι c a hJ M
    obtain ⟨eG⟩ := closedImmersion_unit_kernel_flatBaseChange J.subschemeι JL.subschemeι c a hflat hJ M
    let T := pullbackPushforwardAdjunction JL.subschemeι
    let tF := (pushforward JL.subschemeι).mapIso ((Scheme.Modules.pullback JL.subschemeι).mapIso t)
    let tG := kernel.mapIso (T.unit.app ((Scheme.Modules.pullback a).obj M)) (T.unit.app ML)
      t tF (T.unit_naturality t.hom)
    exact boundComparison J P (eF ≪≫ tF) (eG ≪≫ tG)
  refine ⟨?_, fun d => (h d).2⟩
  constructor
  · rintro ⟨b, hb⟩
    exact ⟨b, fun d hd => by rw [← (h d).1]; exact hb d hd⟩
  · rintro ⟨b, hb⟩
    exact ⟨b, fun d hd => by rw [(h d).1]; exact hb d hd⟩

/-- Transfer the bound at a uniform native regularity index along both field extensions.
Source: Nitsure, Construction of Hilbert and Quot Schemes, arXiv:math/0504590 v1, §5 (checked against source). -/
theorem uniformDegreeBound_of_native_regularity (n : ℕ) (P : Polynomial ℚ)
    (regularityToBound : ∀ (m : ℕ) (J : (degreeProjectiveSpace n).left.IdealSheafData)
      (I : SaturatedIdeal n), ComplexProjPresents I J →
      EventualRank ℂ J P →
      (∀ i : ℕ, 0 < i → Subsingleton
        (GradedModule.H ((idealCechModule n I.ideal).shift ((m : ℤ) - i)) i)) →
      ∀ d ≥ m, ComplexProjDegreeBoundAt P J d) :
    ∃ D : ℕ, ∀ (K : Type) [Field K] [CharZero K]
      (J : (Proj (homogeneousSubmodule (Fin (n + 1)) K)).IdealSheafData),
      EventualRank K J P → ∀ d ≥ D, DegreeBoundAt K J P d := by
  obtain ⟨D, hD⟩ := complexProj_uniform_native_regularity n P
  refine ⟨D, ?_⟩
  intro K _ _ J hJ d hd
  obtain ⟨k, hk, J₀, hmodel⟩ := projectiveIdeal_exists_fg_model K n J
  obtain ⟨σ⟩ := fgIntermediateField_embeds_complex K k hk
  letI : Algebra k ℂ := σ.toAlgebra
  have hK := projectiveComparison (L := K) J₀ P
  have hC := projectiveComparison (L := ℂ) J₀ P
  have hmodelP : EventualRank K (J₀.comap (ProjSpace.map k K n)) P := by
    rw [hmodel]
    exact hJ
  have hkP := hK.1.mpr hmodelP
  have hCP := hC.1.mp hkP
  obtain ⟨I, hIJ, hreg⟩ := hD _ hCP
  have hCbound := regularityToBound D _ I hIJ hCP hreg d hd
  have hKbound := (hK.2 d).mp ((hC.2 d).mpr hCbound)
  exact hmodel ▸ hKbound

#print axioms uniformDegreeBound_of_native_regularity
#print axioms boundComparison
#print axioms projectiveComparison
#print axioms quotient
#print axioms restrictionKernel
#print axioms quotientRank
#print axioms EventualRank
#print axioms DegreeBoundAt

end HodgeLean.Foundations.Library.Hilbert.ProjectiveFieldTransferChecks
