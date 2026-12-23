module

public import HodgeLean.Foundations.Library.Hilbert.ComplexFieldRegularity
public import HodgeLean.Foundations.Library.Hilbert.ComplexProjKernelEvaluation
public import HodgeLean.Foundations.Library.Hilbert.ComplexProjKernelVanishing
import HodgeLean.Foundations.Library.Hilbert.ComplexProjPresentation
import HodgeLean.Foundations.Library.Hilbert.ProjectiveTwistSections
import all HodgeLean.Foundations.Library.Hilbert.ComplexProjKernelEvaluationProofs
import HodgeLean.Foundations.Library.Hilbert.QuotientTwistComparison
import HodgeLean.Foundations.Library.Hilbert.RegularityGeometry
import HodgeLean.Foundations.Library.Hilbert.QuotientTwistComparisonDefs
import HodgeLean.Foundations.Library.BaseChange.CechSchemeIsoTransport
import HodgeLean.Foundations.Library.BaseChange.ProjectiveFibreHSuccVanishing
import HodgeLean.Foundations.Library.BaseChange.ResidueFibreSections
import HodgeLean.Foundations.Library.Hilbert.HilbertFibreIdentificationProofs
import HodgeLean.Foundations.Program.G32Native.PairedConormalGlobalSectionLift
import HodgeLean.Ported.NYLL.SchemeTheory.ProjectiveSpace.TwistingSheafFiniteType
import HodgeLean.Ported.NYLL.SchemeTheory.ProjectiveSpace.TwistingSheafPositiveVanishing

@[expose] public section

noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits MonoidalCategory MvPolynomial ProjSpaceCech
open TopologicalSpace Opposite
open HodgeLean.Foundations.Library.BaseChange
open AlgebraicGeometry.Scheme.Modules

namespace HodgeLean.Foundations.Library.Hilbert.ComplexProjDegreeBoundProofs

open AlgebraicCurves.Geometry.Sheaves.Proofs.Scheme_Modules_bijective_smul_unit_app_of_bijective_smul.AlgebraicGeometry.Scheme.Modules.FramePullback
  (res_eta)

set_option maxHeartbeats 400000 in
private theorem restriction_epi {n : ℕ}
    (J : (degreeProjectiveSpace n).left.IdealSheafData) (d : ℕ) :
    Epi ((pullbackPushforwardAdjunction J.subschemeι).unit.app (projectiveDegreeTwist n d)) := by
  let X := (degreeProjectiveSpace n).left
  let j := J.subschemeι
  let M := projectiveDegreeTwist n d
  let N := (Scheme.Modules.pullback j).obj M
  let q : M ⟶ (pushforward j).obj N := (pullbackPushforwardAdjunction j).unit.app M
  let K := ProjSpace.stdCover ℂ n
  apply (Scheme.Modules.Hom.epi_iff_locallySurjective q).mpr
  intro U t x hx
  have hx' : x ∈ ⨆ i, K.U i := by
    rw [K.iSup_eq_top]
    exact Set.mem_univ x
  obtain ⟨i, hi⟩ := Opens.mem_iSup.mp hx'
  let W := U ⊓ K.U i
  obtain ⟨_, ⟨V, hV, rfl⟩, hxV, hVW⟩ :=
    X.isBasis_affineOpens.exists_subset_of_mem_open (show x ∈ W from ⟨hx, hi⟩) W.isOpen
  have hVU : V ≤ U := hVW.trans inf_le_left
  have hVi : V ≤ ProjSpace.standardOpen ℂ n i.down := hVW.trans inf_le_right
  let a := tensorPowSection (ProjSpace.twistingCoordinateSection ℂ n i.down) d
  let b := QuotientTwistComparison.coordinateFrame j d i.down
  have hf := QuotientTwistComparison.coordinateFrame_isFrameOn j d i.down
    (le_top : j ⁻¹ᵁ V ≤ ⊤) (j.preimage_mono hVi)
  obtain ⟨c, hc⟩ := hf.surjective
    (show Γ(N, j ⁻¹ᵁ V) from ((pushforward j).obj N).presheaf.map (homOfLE hVU).op t)
  obtain ⟨r, hr⟩ := j.app_surjective V hV c
  refine ⟨V, hVU, hxV, r • M.presheaf.map (homOfLE (le_top : V ≤ ⊤)).op a, ?_⟩
  rw [Hom.app_smul]
  have he : q.app V (M.presheaf.map (homOfLE (le_top : V ≤ ⊤)).op a) =
      N.presheaf.map (homOfLE (le_top : j ⁻¹ᵁ V ≤ ⊤)).op b :=
    (res_eta j M (le_top : V ≤ ⊤) a).symm
  rw [he]
  let bV : Γ(N, j ⁻¹ᵁ V) :=
    N.presheaf.map (homOfLE (le_top : j ⁻¹ᵁ V ≤ ⊤)).op b
  change (j.app V r : Γ(J.subscheme, j ⁻¹ᵁ V)) • bV =
    ((pushforward j).obj N).presheaf.map (homOfLE hVU).op t
  exact (congrArg (fun z : Γ(J.subscheme, j ⁻¹ᵁ V) => z • bV) hr).trans hc

set_option maxHeartbeats 400000 in
private theorem ambient_positive_vanishing (n d : ℕ)
    (hM : (projectiveDegreeTwist n d).IsQuasicoherent)
    (C : (degreeProjectiveSpace n).left.OrderedAffineCover) (i : ℕ) :
    Subsingleton ((toOModulePresheaf (R := ℂ) (degreeProjectiveSpace n).hom
      (projectiveDegreeTwist n d)).HSucc C i) := by
  let X := (degreeProjectiveSpace n).left
  let p := (degreeProjectiveSpace n).hom
  let p' := (𝟙 X) ≫ p
  have hp' : IsSeparated p' := by
    dsimp only [p', p]
    rw [Category.id_comp]
    exact inferInstanceAs (IsSeparated (ProjSpace.π ℂ n))
  have h := BaseChange.native_cover_positive_vanishing_transfer ℂ inferInstance X p' hp'
    (projectiveDegreeTwist n d) hM (ProjSpace.stdCoverPullback (𝟙 X)) (C.affinePullback (𝟙 X)) i
    (ProjSpace.twistingSectionPresheaf_subsingleton_HSucc ℂ n d i)
  exact cech_HSucc_subsingleton_of_pullback_iso p p' (Iso.refl X)
    (projectiveDegreeTwist n d) (projectiveDegreeTwist n d)
    ((pullbackId X).app (projectiveDegreeTwist n d)) C i h

set_option maxHeartbeats 400000 in
private theorem restriction_sections_surjective_of_H1 {n d : ℕ}
    (J : (degreeProjectiveSpace n).left.IdealSheafData)
    (C : (degreeProjectiveSpace n).left.OrderedAffineCover)
    (h : let p := (degreeProjectiveSpace n).hom
         let q := (pullbackPushforwardAdjunction J.subschemeι).unit.app (projectiveDegreeTwist n d)
         Subsingleton ((toOModulePresheaf (R := ℂ) p (kernel q)).HSucc C 0)) :
    let q := (pullbackPushforwardAdjunction J.subschemeι).unit.app (projectiveDegreeTwist n d)
    Function.Surjective (((pushforward (degreeProjectiveSpace n).hom).map q).app ⊤) := by
  dsimp only at h ⊢
  let X := (degreeProjectiveSpace n).left
  let p := (degreeProjectiveSpace n).hom
  letI : IsSeparated p := inferInstanceAs (IsSeparated (ProjSpace.π ℂ n))
  let M := projectiveDegreeTwist n d
  let j := J.subschemeι
  let N := (Scheme.Modules.pullback j).obj M
  let F := (pushforward j).obj N
  let q : M ⟶ F := (pullbackPushforwardAdjunction j).unit.app M
  letI : Epi q := restriction_epi J d
  let O : X.Modules := 𝟙_ X.Modules
  letI : O.IsQuasicoherent :=
    (SheafOfModules.isQuasicoherent X.ringCatSheaf).prop_of_iso
      (coproductUniqueIso (fun _ : Fin 1 => SheafOfModules.unit X.ringCatSheaf))
      (inferInstanceAs ((SheafOfModules.free (R := X.ringCatSheaf) (Fin 1)).IsQuasicoherent))
  letI : M.IsQuasicoherent :=
    (SheafOfModules.isQuasicoherent X.ringCatSheaf).prop_of_iso
      ((sheafOfModulesEquivalence X).functor.mapIso (λ_ M))
      (ProjSpace.isQuasicoherent_tensor_twistingSheaf ℂ n O d)
  letI : N.IsQuasicoherent := HilbertFibreIdentificationProofs.pullback_isQuasicoherent j M
  letI : F.IsQuasicoherent := pushforward_isQuasicoherent_of_qcqs j N
  let S := ShortComplex.mk (kernel.ι q) q (kernel.condition q)
  have hS : S.ShortExact := { exact := ShortComplex.exact_kernel q }
  letI : Subsingleton ((toOModulePresheaf (R := ℂ) p (kernel q)).HSucc C 0) := h
  have hs := Program.G32Native.paired_global_sections_surjective_of_cech_h1 p C S hS
  intro z
  obtain ⟨x, hx⟩ := hs (show Γ(F, ⊤) from z)
  exact ⟨x, hx⟩

set_option maxHeartbeats 400000 in
theorem complexProj_quotient_vanishes_and_restriction_surjective_aux {n : ℕ}
    {J : (degreeProjectiveSpace n).left.IdealSheafData} {I : SaturatedIdeal n}
    (hIJ : ComplexProjPresents I J) (m : ℕ)
    (hreg : ∀ i : ℕ, 0 < i → Subsingleton
      (GradedModule.H ((idealCechModule n I.ideal).shift ((m : ℤ) - i)) i))
    (d : ℕ) (hd : m ≤ d) :
    let p := (degreeProjectiveSpace n).hom
    let M := projectiveDegreeTwist n d
    let F := (pushforward J.subschemeι).obj ((Scheme.Modules.pullback J.subschemeι).obj M)
    let q := (pullbackPushforwardAdjunction J.subschemeι).unit.app M
    (∀ (C : (degreeProjectiveSpace n).left.OrderedAffineCover) (i : ℕ),
      Subsingleton ((toOModulePresheaf (R := ℂ) p F).HSucc C i)) ∧
    Function.Surjective (((pushforward p).map q).app ⊤) := by
  dsimp only
  let X := (degreeProjectiveSpace n).left
  let p := (degreeProjectiveSpace n).hom
  letI : IsSeparated p := inferInstanceAs (IsSeparated (ProjSpace.π ℂ n))
  let M := projectiveDegreeTwist n d
  let j := J.subschemeι
  let N := (Scheme.Modules.pullback j).obj M
  let F := (pushforward j).obj N
  let q : M ⟶ F := (pullbackPushforwardAdjunction j).unit.app M
  letI : Epi q := restriction_epi J d
  let O : X.Modules := 𝟙_ X.Modules
  letI : O.IsQuasicoherent :=
    (SheafOfModules.isQuasicoherent X.ringCatSheaf).prop_of_iso
      (coproductUniqueIso (fun _ : Fin 1 => SheafOfModules.unit X.ringCatSheaf))
      (inferInstanceAs ((SheafOfModules.free (R := X.ringCatSheaf) (Fin 1)).IsQuasicoherent))
  letI : M.IsQuasicoherent :=
    (SheafOfModules.isQuasicoherent X.ringCatSheaf).prop_of_iso
      ((sheafOfModulesEquivalence X).functor.mapIso (λ_ M))
      (ProjSpace.isQuasicoherent_tensor_twistingSheaf ℂ n O d)
  letI : N.IsQuasicoherent := HilbertFibreIdentificationProofs.pullback_isQuasicoherent j M
  letI : F.IsQuasicoherent := pushforward_isQuasicoherent_of_qcqs j N
  let S := ShortComplex.mk (kernel.ι q) q (kernel.condition q)
  have hS : S.ShortExact := { exact := ShortComplex.exact_kernel q }
  constructor
  · intro C i
    let T := toOModulePresheafAffSES p S hS
    letI : Subsingleton ((toOModulePresheaf (R := ℂ) p (kernel q)).HSucc C (i + 1)) :=
      complexProj_kernel_vanishes_of_native_regularity hIJ m hreg d hd C (i + 1)
    have hM := ambient_positive_vanishing n d inferInstance C i
    letI : Subsingleton ((toOModulePresheaf (R := ℂ) p M).HSucc C i) := hM
    exact (T.HSuccMap_proj_surjective_of_subsingleton C i).subsingleton
  · let C := ProjSpace.stdCover ℂ n
    exact restriction_sections_surjective_of_H1 J C
      (complexProj_kernel_vanishes_of_native_regularity hIJ m hreg d hd C 0)

attribute [local instance] MvPolynomial.gradedAlgebra

open AlgebraicCurves.Cohomology.Cech.Proofs.OModulePresheaf_cechFinite_unit_of_isClosedImmersion_proj.AlgebraicGeometry.ProjSpace.ClosedImmCech
  (testAt)

set_option maxHeartbeats 400000 in
private theorem restriction_on_chart {n d : ℕ}
    (J : (degreeProjectiveSpace n).left.IdealSheafData)
    (a : homogeneousSubmodule (Fin (n + 1)) ℂ d) (i : Fin (n + 1)) :
    let U := ProjSpace.standardOpen ℂ n i
    let M := projectiveDegreeTwist n d
    let q := (pullbackPushforwardAdjunction J.subschemeι).unit.app M
    let N := (Scheme.Modules.pullback J.subschemeι).obj M
    let b := QuotientTwistComparison.coordinateFrame J.subschemeι d i
    q.app U (M.presheaf.map (homOfLE (le_top : U ≤ ⊤)).op
      (ProjSpace.polynomialTwistingSection ℂ n d a)) =
      testAt J.subschemeι d i a • N.presheaf.map
        (homOfLE (le_top : J.subschemeι ⁻¹ᵁ U ≤ ⊤)).op b := by
  dsimp only
  rw [ProjSpace.polynomialTwistingSection_restrict, ProjSpace.homogeneousTwistingLocalSection,
    Hom.app_smul]
  let j := J.subschemeι
  let U := ProjSpace.standardOpen ℂ n i
  let M := projectiveDegreeTwist n d
  let N := (Scheme.Modules.pullback j).obj M
  have h := (res_eta j M (le_top : U ≤ ⊤)
    (tensorPowSection (ProjSpace.twistingCoordinateSection ℂ n i) d)).symm
  exact congrArg (fun b : Γ(N, j ⁻¹ᵁ U) => testAt j d i a • b) h

set_option maxHeartbeats 400000 in
private theorem rank_eq_hilbertFunction_of_surjective {n d : ℕ}
    {J : (degreeProjectiveSpace n).left.IdealSheafData} {I : SaturatedIdeal n}
    (hIJ : ComplexProjPresents I J)
    (hs : let p := (degreeProjectiveSpace n).hom
          let q := (pullbackPushforwardAdjunction J.subschemeι).unit.app (projectiveDegreeTwist n d)
          Function.Surjective (((pushforward p).map q).app ⊤)) :
    complexProjQuotientRank J d = quotientHilbertFunction n I.ideal d := by
  let p := (degreeProjectiveSpace n).hom
  let j := J.subschemeι
  let M := projectiveDegreeTwist n d
  let N := (Scheme.Modules.pullback j).obj M
  let F := (pushforward j).obj N
  let q : M ⟶ F := (pullbackPushforwardAdjunction j).unit.app M
  let e := projectiveTwistSectionEquiv ℂ n d
  let L := ((toOModulePresheafHom p q).app ⊤).comp e.toLinearMap
  have hL : Function.Surjective L := (show Function.Surjective
    ((toOModulePresheafHom p q).app ⊤) from hs).comp e.surjective
  have hker : L.ker = equationSpace n I.ideal d := by
    ext a
    rw [LinearMap.mem_ker]
    change q.app ⊤ (e a) = 0 ↔ _
    rw [projectiveTwistSectionEquiv_apply]
    exact ComplexProjKernelEvaluationProofs.polynomial_global_kernel hIJ a
  let Q := (Submodule.quotEquivOfEq _ _ hker.symm).trans (L.quotKerEquivOfSurjective hL)
  let E := (pushforwardSectionsEquiv j p N ⊤).trans
    ((toOModulePresheaf (j ≫ p) N).resEq (Scheme.Hom.preimage_top j))
  obtain ⟨H⟩ := QuotientTwistComparison.globalSections (ι := j) d
  exact (QuotientTwistComparison.finrank_pushforward J d).symm.trans
    ((Q.trans (E.trans H.symm)).finrank_eq.symm)

set_option maxHeartbeats 400000 in
theorem complexProj_degreeBoundAt_of_native_regularity_aux {n : ℕ} (P : Polynomial ℚ) (m : ℕ)
    (J : (degreeProjectiveSpace n).left.IdealSheafData) (I : SaturatedIdeal n)
    (hIJ : ComplexProjPresents I J)
    (hP : ∃ b : ℕ, ∀ d ≥ b, (complexProjQuotientRank J d : ℚ) = P.eval (d : ℚ))
    (hreg : ∀ i : ℕ, 0 < i → Subsingleton
      (GradedModule.H ((idealCechModule n I.ideal).shift ((m : ℤ) - i)) i)) :
    ∀ d ≥ m, ComplexProjDegreeBoundAt P J d := by
  intro d hd
  obtain ⟨hq, hs⟩ := complexProj_quotient_vanishes_and_restriction_surjective_aux hIJ m hreg d hd
  refine ⟨complexProj_kernel_counit_epi_of_native_regularity hIJ m hreg d hd, ?_, ?_⟩
  · intro C i
    exact ⟨complexProj_kernel_vanishes_of_native_regularity hIJ m hreg d hd C i, hq C i⟩
  · obtain ⟨a, ha⟩ := complexProj_eventual_sectionRank hIJ
    obtain ⟨b, hb⟩ := hP
    have hevent : ∃ c : ℕ, ∀ k ≥ c,
        (quotientHilbertFunction n I.ideal k : ℚ) = P.eval (k : ℚ) := by
      refine ⟨max a b, fun k hk => ?_⟩
      rw [ha k ((le_max_left a b).trans hk)]
      exact hb k ((le_max_right a b).trans hk)
    have hpost : (quotientHilbertFunction n I.ideal d : ℚ) = P.eval (d : ℚ) :=
      native_regularity_postulation_aux n I.ideal I.homogeneous I.saturated m hreg P hevent d hd
    rw [rank_eq_hilbertFunction_of_surjective hIJ hs, ← hpost, Nat.floor_natCast]

#print axioms complexProj_quotient_vanishes_and_restriction_surjective_aux
#print axioms complexProj_degreeBoundAt_of_native_regularity_aux

end HodgeLean.Foundations.Library.Hilbert.ComplexProjDegreeBoundProofs
