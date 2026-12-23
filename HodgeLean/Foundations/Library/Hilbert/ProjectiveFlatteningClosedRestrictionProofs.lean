module

public import HodgeLean.Foundations.Library.Hilbert.ProjectiveFlatteningRanksDefs
public import HodgeLean.Foundations.Library.BaseChange.PushforwardBaseChangeChartTensorDefs
import HodgeLean.Foundations.Library.Hilbert.ProjectiveFlatteningClosedUnit
import HodgeLean.Foundations.Library.Hilbert.ProjectiveFlatteningClosedUnitSteps
import HodgeLean.Foundations.Library.Hilbert.ProjectivePresentsBaseChange
import HodgeLean.Foundations.Library.Hilbert.ProjectiveFiniteCoefficients
import HodgeLean.Foundations.Library.Hilbert.HilbertFibreIdentificationProofs
import HodgeLean.Foundations.Library.BaseChange.AffinePushforwardLocalization
import HodgeLean.Foundations.Library.BaseChange.FiniteCoherentPushforward
import HodgeLean.Foundations.Library.BaseChange.ProjectiveSpaceUnit
import HodgeLean.Foundations.Curves.Picard.LineBundles.DivisorPullbackSquares

/-! # Statement: sections of `𝒪_Z(d)` restricted to the base change along a closed immersion

The two targets of `ProjectiveFlatteningClosedRestriction.lean`: in high twist, the restriction
of global sections of `𝒪_Z(d)` on `ℙⁿ_S` to `ℙⁿ_T`, for a closed immersion `T ⟶ S`, is surjective
(`projectiveFlattening_closedRestriction_surjective_aux`) and its kernel lies in
`ker(Γ(S) → Γ(T)) • Γ(𝒪_Z(d))` (`projectiveFlattening_closedRestriction_kernel_aux`).

Bodies. With the presenting isomorphism `e : Proj Γ(S)[x₀..xₙ] ≅ ℙⁿ_S` and `N_d = e⁻¹^* 𝒪(d)`,
`F(d) ≅ i_* 𝒪_Z ⊗ N_d` (`ambientTwist_iso_tensor`: projection map of `i : Z ⟶ ℙⁿ_S` and the
coefficient extension of `𝒪(d)`), and the unit along `a : ℙⁿ_T ⟶ ℙⁿ_S` at `F(d)` is the unit at
`G = i_* 𝒪_Z` tensored with `N_d`, up to isomorphisms (`unit_app_surjective_of_twistIso`). C1:
the unit at `G` is an epimorphism (`closedImmersion_unit_epi_of_isQuasicoherent`), so the generic
Serre step `twist_sections_surjective_eventually_of_finite` (at the finite map `e⁻¹`) makes its
twist surjective on global sections for `d ≫ 0`. C2: a section killed by the unit comes from the
kernel `K` of the unit at `G`, tensored with `N_d` (exactness of `- ⊗ N_d`), hence, by the Serre
step for the epimorphism `E ⟶ K` of `closedImmersion_unit_kernel_generation`, from `E ⊗ N_d`,
whose image lies in `ker(Γ(S) → Γ(T)) • Γ(G ⊗ N_d)`.
-/

@[expose] public section

noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open HodgeLean.Foundations.Algebraic
open HodgeLean.Foundations.Curves.Picard.Families (Product productMap)
open MonoidalCategory

namespace HodgeLean.Foundations.Library.Hilbert

namespace ProjectiveFlatteningClosedRestrictionProofs

attribute [local instance] MvPolynomial.gradedAlgebra

/-- The module `F(d) = i_* (pr₁ ∘ i)^* 𝒪(d)` of the closed half of B6 is `i_* 𝒪_Z ⊗ e⁻¹^* 𝒪(d)`
for the presenting isomorphism `e : Proj Γ(S)[x₀..xₙ] ≅ ℙⁿ_S`: the projection map of `i`
(invertible for an invertible twist) and the coefficient extension of `𝒪(d)` along
`Proj Γ(S)[x] ⟶ Proj ℂ[x]`. -/
theorem ambientTwist_iso_tensor (n d : ℕ) {S : Over (Spec ↧ℂ)} [IsAffine S.left]
    (J : (Product (degreeProjectiveSpace n) S).IdealSheafData)
    (e : Proj (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) Γ(S.left, ⊤)) ≅
      Product (degreeProjectiveSpace n) S)
    (hfst : letI : Algebra ℂ Γ(S.left, ⊤) :=
        (Spec.preimage (S.left.isoSpec.inv ≫ S.hom)).hom.toAlgebra
      e.hom ≫ Limits.pullback.fst (degreeProjectiveSpace n).hom S.hom =
        ProjSpace.map ℂ Γ(S.left, ⊤) n) :
    Nonempty ((Scheme.Modules.pushforward J.subschemeι).obj
        ((Scheme.Modules.pullback (J.subschemeι ≫
          Limits.pullback.fst (degreeProjectiveSpace n).hom S.hom)).obj
          (projectiveDegreeTwist n d)) ≅
      (Scheme.Modules.pushforward J.subschemeι).obj (𝟙_ J.subscheme.Modules) ⊗
        (Scheme.Modules.pullback e.inv).obj
          ((ProjSpace.twistingSheaf Γ(S.left, ⊤) n).tensorPow d)) := by
  let : Algebra ℂ Γ(S.left, ⊤) := (Spec.preimage (S.left.isoSpec.inv ≫ S.hom)).hom.toAlgebra
  obtain ⟨τ⟩ := projectiveTwist_coefficientExtension_commRing ℂ Γ(S.left, ⊤) n d
  let j := J.subschemeι ≫ e.inv
  have hj : j ≫ ProjSpace.map ℂ Γ(S.left, ⊤) n =
      J.subschemeι ≫ Limits.pullback.fst (degreeProjectiveSpace n).hom S.hom := by
    change (J.subschemeι ≫ e.inv) ≫ ProjSpace.map ℂ Γ(S.left, ⊤) n = _
    rw [← hfst, Category.assoc, Iso.inv_hom_id_assoc]
  let N := (Scheme.Modules.pullback e.inv).obj
    ((ProjSpace.twistingSheaf Γ(S.left, ⊤) n).tensorPow d)
  have hN : N.IsInvertible :=
    ClosedSubschemeSerreVanishingProofs.pullback_twist_isInvertible e.inv d
  have := pushforwardProjectionMap_isIso J.subschemeι (𝟙_ J.subscheme.Modules) N hN
  let ψ : 𝟙_ J.subscheme.Modules ⊗ (Scheme.Modules.pullback J.subschemeι).obj N ≅
      (Scheme.Modules.pullback (J.subschemeι ≫
        Limits.pullback.fst (degreeProjectiveSpace n).hom S.hom)).obj
        (projectiveDegreeTwist n d) :=
    MonoidalCategoryStruct.leftUnitor _ ≪≫
      (Scheme.Modules.pullbackComp J.subschemeι e.inv).app _ ≪≫
      (Scheme.Modules.pullback j).mapIso τ.symm ≪≫
      (Scheme.Modules.pullbackComp j (ProjSpace.map ℂ Γ(S.left, ⊤) n)).app _ ≪≫
      (Scheme.Modules.pullbackCongr hj).app _
  exact ⟨(Scheme.Modules.pushforward J.subschemeι).mapIso ψ.symm ≪≫
    (asIso (pushforwardProjectionMap J.subschemeι (𝟙_ J.subscheme.Modules) N)).symm⟩

/-- Proof of `projectiveFlattening_closedRestriction_surjective`. -/
theorem projectiveFlattening_closedRestriction_surjective_aux
    (n : ℕ) {S T : Over (Spec ↧ℂ)}
    [IsAffine S.left] [IsLocallyNoetherian S.left]
    (J : (Product (degreeProjectiveSpace n) S).IdealSheafData)
    (g : T ⟶ S) [IsClosedImmersion g.left] :
    ∃ D : ℕ, ∀ d ≥ D,
      let X := degreeProjectiveSpace n
      let p := Limits.pullback.snd X.hom S.hom
      let q := Limits.pullback.snd X.hom T.hom
      let F := (Scheme.Modules.pushforward J.subschemeι).obj
        ((Scheme.Modules.pullback (J.subschemeι ≫ Limits.pullback.fst X.hom S.hom)).obj
          (projectiveDegreeTwist n d))
      Function.Surjective (HodgeLean.Foundations.Library.BaseChange.sectionUnitOn
        (productMap X g) F (p ⁻¹ᵁ ⊤) (q ⁻¹ᵁ ⊤)
        (HodgeLean.Foundations.Library.BaseChange.pushforwardBaseChange_preimage_le p q
          (productMap X g) g.left
          (HodgeLean.Foundations.Curves.Picard.LineBundles.productMap_isPullback X g).w.symm
          ⊤ ⊤ g.left.preimage_top.ge)) := by
  let : Algebra ℂ Γ(S.left, ⊤) := (Spec.preimage (S.left.isoSpec.inv ≫ S.hom)).hom.toAlgebra
  have : IsNoetherianRing Γ(S.left, ⊤) :=
    IsLocallyNoetherian.component_noetherian ⟨⊤, isAffineOpen_top _⟩
  obtain ⟨e, hfst, -⟩ := ProjectivePresentsBaseChange.exists_presentingIso n (S := S)
  have : IsClosedImmersion (productMap (degreeProjectiveSpace n) g) :=
    MorphismProperty.of_isPullback (P := @IsClosedImmersion)
      (HodgeLean.Foundations.Curves.Picard.LineBundles.productMap_isPullback
        (degreeProjectiveSpace n) g).flip inferInstance
  have := Scheme.Modules.isQuasicoherent_unit_module J.subscheme
  have := Scheme.Modules.isFiniteType_unit_module J.subscheme
  let G : (Product (degreeProjectiveSpace n) S).Modules :=
    (Scheme.Modules.pushforward J.subschemeι).obj (𝟙_ J.subscheme.Modules)
  have : G.IsQuasicoherent := Scheme.Modules.isQuasicoherent_affinePushforward J.subschemeι _
  have : G.IsFiniteType := Scheme.Modules.isFiniteType_finitePushforward J.subschemeι _
  let a := productMap (degreeProjectiveSpace n) g
  have : ((Scheme.Modules.pullback a).obj G).IsQuasicoherent :=
    HilbertFibreIdentificationProofs.pullback_isQuasicoherent a G
  have : ((Scheme.Modules.pushforward a).obj
      ((Scheme.Modules.pullback a).obj G)).IsQuasicoherent :=
    Scheme.Modules.isQuasicoherent_affinePushforward a _
  obtain ⟨c, hc⟩ :=
    ProjectiveFlatteningClosedUnitSteps.twist_sections_surjective_eventually_of_finite
      (G := G) (H := (Scheme.Modules.pushforward a).obj ((Scheme.Modules.pullback a).obj G))
      e.inv ((Scheme.Modules.pullbackPushforwardAdjunction a).unit.app G)
      (ProjectiveFlatteningClosedUnitSteps.closedImmersion_unit_epi_of_isQuasicoherent a G)
  refine ⟨c, fun d hd => ?_⟩
  intro X p q F
  obtain ⟨ε⟩ := ambientTwist_iso_tensor n d J e hfst
  have hsurj := ProjectiveFlatteningClosedUnitSteps.unit_app_surjective_of_twistIso a
    (ClosedSubschemeSerreVanishingProofs.pullback_twist_isInvertible e.inv d) ε ⊤ (hc d hd)
  exact ProjectiveFlatteningClosedUnitSteps.sectionUnitOn_surjective_of_unit a F (p ⁻¹ᵁ ⊤)
    (q ⁻¹ᵁ ⊤) _ (le_top.trans (Scheme.Hom.preimage_top q).ge)
    (ProjectiveFlatteningClosedUnitSteps.app_surjective_of_eq_top _
      (Scheme.Hom.preimage_top p) hsurj)

/-- Proof of `projectiveFlattening_closedRestriction_kernel`. -/
theorem projectiveFlattening_closedRestriction_kernel_aux
    (n : ℕ) {S T : Over (Spec ↧ℂ)}
    [IsAffine S.left] [IsLocallyNoetherian S.left]
    (J : (Product (degreeProjectiveSpace n) S).IdealSheafData)
    (g : T ⟶ S) [IsClosedImmersion g.left] :
    ∃ D : ℕ, ∀ d ≥ D,
      let X := degreeProjectiveSpace n
      let p := Limits.pullback.snd X.hom S.hom
      let q := Limits.pullback.snd X.hom T.hom
      let F := (Scheme.Modules.pushforward J.subschemeι).obj
        ((Scheme.Modules.pullback (J.subschemeι ≫ Limits.pullback.fst X.hom S.hom)).obj
          (projectiveDegreeTwist n d))
      ∀ s : Γ((Scheme.Modules.pushforward p).obj F, ⊤),
        HodgeLean.Foundations.Library.BaseChange.sectionUnitOn
          (productMap X g) F (p ⁻¹ᵁ ⊤) (q ⁻¹ᵁ ⊤)
          (HodgeLean.Foundations.Library.BaseChange.pushforwardBaseChange_preimage_le p q
            (productMap X g) g.left
            (HodgeLean.Foundations.Curves.Picard.LineBundles.productMap_isPullback X g).w.symm
            ⊤ ⊤ g.left.preimage_top.ge) s = 0 →
          s ∈ RingHom.ker (g.left.appLE ⊤ ⊤ g.left.preimage_top.ge).hom •
            (⊤ : Submodule Γ(S.left, ⊤) Γ((Scheme.Modules.pushforward p).obj F, ⊤)) := by
  let : Algebra ℂ Γ(S.left, ⊤) := (Spec.preimage (S.left.isoSpec.inv ≫ S.hom)).hom.toAlgebra
  have : IsNoetherianRing Γ(S.left, ⊤) :=
    IsLocallyNoetherian.component_noetherian ⟨⊤, isAffineOpen_top _⟩
  obtain ⟨e, hfst, -⟩ := ProjectivePresentsBaseChange.exists_presentingIso n (S := S)
  have : IsClosedImmersion (productMap (degreeProjectiveSpace n) g) :=
    MorphismProperty.of_isPullback (P := @IsClosedImmersion)
      (HodgeLean.Foundations.Curves.Picard.LineBundles.productMap_isPullback
        (degreeProjectiveSpace n) g).flip inferInstance
  have := Scheme.Modules.isQuasicoherent_unit_module J.subscheme
  have := Scheme.Modules.isFiniteType_unit_module J.subscheme
  let G : (Product (degreeProjectiveSpace n) S).Modules :=
    (Scheme.Modules.pushforward J.subschemeι).obj (𝟙_ J.subscheme.Modules)
  have : G.IsQuasicoherent := Scheme.Modules.isQuasicoherent_affinePushforward J.subschemeι _
  have : G.IsFiniteType := Scheme.Modules.isFiniteType_finitePushforward J.subschemeι _
  let a := productMap (degreeProjectiveSpace n) g
  have : ((Scheme.Modules.pullback a).obj G).IsQuasicoherent :=
    HilbertFibreIdentificationProofs.pullback_isQuasicoherent a G
  have : ((Scheme.Modules.pushforward a).obj
      ((Scheme.Modules.pullback a).obj G)).IsQuasicoherent :=
    Scheme.Modules.isQuasicoherent_affinePushforward a _
  have hepi := ProjectiveFlatteningClosedUnitSteps.closedImmersion_unit_epi_of_isQuasicoherent a G
  have : (kernel ((Scheme.Modules.pullbackPushforwardAdjunction a).unit.app G)).IsQuasicoherent :=
    SheafOfModules.isQuasicoherent_kernel_native
      (M := G) (N := (Scheme.Modules.pushforward a).obj ((Scheme.Modules.pullback a).obj G)) _
  obtain ⟨E, hEqc, hEft, φ, hφ, hmem⟩ := closedImmersion_unit_kernel_generation a
    (Limits.pullback.snd (degreeProjectiveSpace n).hom S.hom)
    (Limits.pullback.snd (degreeProjectiveSpace n).hom T.hom) g.left
    (HodgeLean.Foundations.Curves.Picard.LineBundles.productMap_isPullback
      (degreeProjectiveSpace n) g) G
  obtain ⟨c, hc⟩ :=
    ProjectiveFlatteningClosedUnitSteps.twist_sections_surjective_eventually_of_finite
      (G := E) (H := kernel ((Scheme.Modules.pullbackPushforwardAdjunction a).unit.app G))
      e.inv φ hφ
  refine ⟨c, fun d hd => ?_⟩
  intro X p q F s hs
  let N := (Scheme.Modules.pullback e.inv).obj
    ((ProjSpace.twistingSheaf Γ(S.left, ⊤) n).tensorPow d)
  have hN : N.IsInvertible :=
    ClosedSubschemeSerreVanishingProofs.pullback_twist_isInvertible e.inv d
  obtain ⟨ε⟩ := ambientTwist_iso_tensor n d J e hfst
  have h1 := ProjectiveFlatteningClosedUnitSteps.unit_app_eq_zero_of_sectionUnitOn a F
    (p ⁻¹ᵁ ⊤) (q ⁻¹ᵁ ⊤) _ (le_top.trans (Scheme.Hom.preimage_top q).ge) s hs
  have h2 := ProjectiveFlatteningClosedUnitSteps.unit_app_eq_zero_of_twistIso a hN ε
    (p ⁻¹ᵁ ⊤) s h1
  let S₀ : ShortComplex (Product (degreeProjectiveSpace n) S).Modules :=
    ShortComplex.mk (kernel.ι ((Scheme.Modules.pullbackPushforwardAdjunction a).unit.app G))
      ((Scheme.Modules.pullbackPushforwardAdjunction a).unit.app G) (kernel.condition _)
  have hS₀ : S₀.ShortExact :=
    { exact := ShortComplex.exact_kernel _
      mono_f := inferInstance
      epi_g := hepi }
  have hT := hN.shortExact_tensorRight S₀ hS₀
  have := hT.mono_f
  obtain ⟨k, hk⟩ := Scheme.Modules.exists_app_eq_of_exact_of_app_eq_zero
    (S₀.map (tensorRight N)) hT.exact (p ⁻¹ᵁ ⊤) (ε.hom.app (p ⁻¹ᵁ ⊤) s) h2
  obtain ⟨x, hx⟩ := ProjectiveFlatteningClosedUnitSteps.app_surjective_of_eq_top (φ ▷ N)
    (Scheme.Hom.preimage_top p) (hc d hd) k
  have h5 := hmem N hN x
  have h6 : ((φ ≫ kernel.ι ((Scheme.Modules.pullbackPushforwardAdjunction a).unit.app G)) ▷
      N).app (p ⁻¹ᵁ ⊤) x = ε.hom.app (p ⁻¹ᵁ ⊤) s := by
    rw [comp_whiskerRight, Scheme.Modules.Hom.comp_app, ConcreteCategory.comp_apply, hx]
    exact hk
  rw [h6] at h5
  have h7 := ProjectiveFlatteningClosedUnitSteps.app_mem_smul_top
    ((Scheme.Modules.pushforward p).map ε.inv) _ _ h5
  have h8 : ((Scheme.Modules.pushforward p).map ε.inv).app ⊤ (ε.hom.app (p ⁻¹ᵁ ⊤) s) = s := by
    change ε.inv.app (p ⁻¹ᵁ ⊤) (ε.hom.app (p ⁻¹ᵁ ⊤) s) = s
    have h := congrArg (fun ψ => (Scheme.Modules.Hom.app ψ (p ⁻¹ᵁ ⊤)) s) ε.hom_inv_id
    exact h
  rw [h8] at h7
  exact h7

#print axioms ambientTwist_iso_tensor
#print axioms projectiveFlattening_closedRestriction_surjective_aux
#print axioms projectiveFlattening_closedRestriction_kernel_aux

end ProjectiveFlatteningClosedRestrictionProofs

end HodgeLean.Foundations.Library.Hilbert
