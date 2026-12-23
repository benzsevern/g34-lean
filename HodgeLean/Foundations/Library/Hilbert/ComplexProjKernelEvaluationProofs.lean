module

public import HodgeLean.Foundations.Library.Hilbert.ComplexProjKernelEvaluationDefs
public import HodgeLean.Foundations.Library.Hilbert.ComplexFieldRegularity
public import HodgeLean.Foundations.Library.Hilbert.RegularityGeometry
import HodgeLean.Foundations.Library.BaseChange.PushforwardBaseChangeChartTensorProofs
import HodgeLean.Ported.NYLL.SchemeTheory.Modules.Sections.AffineEpi
import HodgeLean.Foundations.Library.BaseChange.AffinePushforwardLocalization
import HodgeLean.Foundations.Library.BaseChange.LineCoherence
import HodgeLean.Foundations.Algebraic.GrassmannianSheafQuot
import HodgeLean.Ported.NYLL.SchemeTheory.Modules.Quasicoherent.QuasicoherentKernelGlobal
import HodgeLean.Foundations.Library.BaseChange.ResidueFibreSections
import HodgeLean.Foundations.Library.Hilbert.HilbertFibreIdentificationProofs
import HodgeLean.Foundations.Library.Hilbert.ProjectiveTwistSections
import HodgeLean.Foundations.Library.Hilbert.QuotientHilbertCech
import HodgeLean.Foundations.Library.Hilbert.QuotientTwistComparisonDefs
import HodgeLean.Ported.NYLL.SchemeTheory.Modules.LocalMorphisms
import all HodgeLean.Ported.NYLL.SchemeTheory.Modules.Sections.GlobalGeneratingSections
import HodgeLean.Ported.NYLL.SchemeTheory.Modules.Submodules.KernelSubmodule
import HodgeLean.Ported.NYLL.SchemeTheory.ProjectiveSpace.TwistingSheafFiniteType

@[expose] public section

noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits MvPolynomial ProjSpaceCech
open AlgebraicGeometry.Scheme.Modules HomogeneousLocalization TopologicalSpace Opposite

namespace HodgeLean.Foundations.Library.Hilbert.ComplexProjKernelEvaluationProofs

attribute [local instance] MvPolynomial.gradedAlgebra

open HodgeLean.Foundations.Library.BaseChange
open scoped TensorProduct

local notation "G[" n "]" => homogeneousSubmodule (Fin (n + 1)) ℂ

open AlgebraicCurves.Cohomology.Cech.Proofs.OModulePresheaf_cechFinite_unit_of_isClosedImmersion_proj.AlgebraicGeometry.ProjSpace.ClosedImmCech
  (testAt mem_J_homogeneous)

open AlgebraicCurves.Geometry.Sheaves.Proofs.Scheme_Modules_bijective_smul_unit_app_of_bijective_smul.AlgebraicGeometry.Scheme.Modules.FramePullback
  (res_eta)


private theorem counit_on_chart_unit {X Y : Scheme.{0}} (p : X ⟶ Y)
    (K : X.Modules) (U : X.Opens) (s : Γ(K, p ⁻¹ᵁ (⊤ : Y.Opens))) :
    let h : U ≤ p ⁻¹ᵁ (⊤ : Y.Opens) := le_top
    ((pullbackPushforwardAdjunction p).counit.app K).app U
      (sectionUnitOn p ((pushforward p).obj K) ⊤ U h s) =
        K.presheaf.map (homOfLE h).op s := by
  dsimp only
  let adj := pullbackPushforwardAdjunction p
  let F := (Scheme.Modules.pullback p).obj ((pushforward p).obj K)
  have h : U ≤ p ⁻¹ᵁ (⊤ : Y.Opens) := le_top
  let V := p ⁻¹ᵁ (⊤ : Y.Opens)
  let ε := adj.counit.app K
  let η := adj.unit.app ((pushforward p).obj K)
  change ε.app U (F.presheaf.map (homOfLE h).op (η.app ⊤ s)) = _
  have hn := HodgeLean.Foundations.Algebraic.f5sheaf_hom_naturality_apply ε
    (homOfLE h) (η.app ⊤ s)
  have ht := congrArg (fun f => (Hom.app (X := Y) f ⊤) s)
    (adj.right_triangle_components K)
  change ε.app V (η.app ⊤ s) = s at ht
  exact hn.symm.trans (congrArg _ ht)

private theorem counit_chart_range {X Y : Scheme.{0}} [IsAffine Y] (p : X ⟶ Y)
    (K : X.Modules) [((pushforward p).obj K).IsQuasicoherent]
    (U : X.Opens) (hU : IsAffineOpen U) :
    let h : U ≤ p ⁻¹ᵁ (⊤ : Y.Opens) := le_top
    (((pullbackPushforwardAdjunction p).counit.app K).val.app (op U)).hom.range =
      Submodule.span Γ(X, U) (Set.range (fun s : Γ(K, p ⁻¹ᵁ (⊤ : Y.Opens)) =>
        K.presheaf.map (homOfLE h).op s)) := by
  dsimp only
  have h : U ≤ p ⁻¹ᵁ (⊤ : Y.Opens) := le_top
  letI : Algebra Γ(Y, (⊤ : Y.Opens)) Γ(X, U) := (p.appLE ⊤ U h).hom.toAlgebra
  let M := (pushforward p).obj K
  let e := PushforwardBaseChangeChartTensorProofs.chartTensorEquiv p M ⊤
    (isAffineOpen_top Y) U hU h
  let ε : Γ((Scheme.Modules.pullback p).obj M, U) →ₗ[Γ(X, U)] Γ(K, U) :=
    ((pullbackPushforwardAdjunction p).counit.app K).val.app (op U) |>.hom
  let H := Submodule.span Γ(X, U) (Set.range
    (fun s : Γ(K, p ⁻¹ᵁ (⊤ : Y.Opens)) => K.presheaf.map (homOfLE h).op s))
  change ε.range = H
  have he (s : Γ(M, ⊤)) :
      ε (e ((1 : Γ(X, U)) ⊗ₜ[Γ(Y, (⊤ : Y.Opens))] s)) =
        K.presheaf.map (homOfLE h).op s := by
    rw [show e ((1 : Γ(X, U)) ⊗ₜ[Γ(Y, (⊤ : Y.Opens))] s) = sectionUnitOn p M ⊤ U h s
      from PushforwardBaseChangeChartTensorProofs.chartTensorEquiv_one_tmul p M ⊤
        (isAffineOpen_top Y) U hU h s]
    exact counit_on_chart_unit p K U s
  apply le_antisymm
  · rintro _ ⟨x, rfl⟩
    obtain ⟨t, rfl⟩ := e.surjective x
    induction t using TensorProduct.induction_on with
    | zero =>
      change ε (e 0) ∈ H
      rw [e.map_zero, ε.map_zero]
      exact H.zero_mem
    | tmul a s =>
      have hs : ε (e ((1 : Γ(X, U)) ⊗ₜ[Γ(Y, (⊤ : Y.Opens))] s)) ∈ H := by
        rw [he]
        exact Submodule.subset_span ⟨s, rfl⟩
      have ht : a ⊗ₜ[Γ(Y, (⊤ : Y.Opens))] s =
          a • ((1 : Γ(X, U)) ⊗ₜ[Γ(Y, (⊤ : Y.Opens))] s) := by
        rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one]
      change ε (e _) ∈ H
      rw [ht, e.map_smul, ε.map_smul]
      exact H.smul_mem a hs
    | add t t' ht ht' =>
      change ε (e (t + t')) ∈ H
      rw [e.map_add, ε.map_add]
      exact H.add_mem ht ht'
  · apply Submodule.span_le.mpr
    rintro _ ⟨s, rfl⟩
    exact ⟨e ((1 : Γ(X, U)) ⊗ₜ[Γ(Y, (⊤ : Y.Opens))] s), he s⟩

private theorem kernel_app_range {X : Scheme.{0}} {M N : X.Modules} (q : M ⟶ N)
    (U : X.Opens) (x : Γ(M, U)) :
    (∃ y : Γ(kernel q, U), (kernel.ι q).app U y = x) ↔ q.app U x = 0 := by
  constructor
  · rintro ⟨y, rfl⟩
    change (((kernel.ι q).app U) ≫ q.app U) y = 0
    rw [← Hom.comp_app, kernel.condition, Hom.zero_app]
    rfl
  · intro hx
    let e := SheafOfModules.kernelSubmoduleIso q
    let y : Γ((SheafOfModules.kernelSubmodule q).toSheafOfModules, U) := ⟨x, hx⟩
    let a := Hom.app (X := X) e.hom U
    refine ⟨a y, ?_⟩
    have h := congrArg
      (fun φ : (SheafOfModules.kernelSubmodule q).toSheafOfModules ⟶ M =>
        Hom.app (X := X) φ U y)
      (SheafOfModules.kernelSubmoduleIso_hom_ι q)
    have happ := Hom.comp_app (X := X) (U := U) e.hom (kernel.ι q)
    exact (congrArg (fun f => f y) happ).symm.trans h

private theorem chart_frame_kernel {n d : ℕ}
    (J : (degreeProjectiveSpace n).left.IdealSheafData) (i : Fin (n + 1))
    (r : Γ((degreeProjectiveSpace n).left, ProjSpace.standardOpen ℂ n i)) :
    let U := ProjSpace.standardOpen ℂ n i
    let M := projectiveDegreeTwist n d
    let q := (pullbackPushforwardAdjunction J.subschemeι).unit.app M
    let t := M.presheaf.map (homOfLE (le_top : U ≤ ⊤)).op
      (tensorPowSection (ProjSpace.twistingCoordinateSection ℂ n i) d)
    q.app U (r • t) = 0 ↔ J.subschemeι.app U r = 0 := by
  dsimp only
  let U := ProjSpace.standardOpen ℂ n i
  let j := J.subschemeι
  let M := projectiveDegreeTwist n d
  let q : M ⟶ (pushforward j).obj ((Scheme.Modules.pullback j).obj M) :=
    (pullbackPushforwardAdjunction j).unit.app M
  let t := tensorPowSection (ProjSpace.twistingCoordinateSection ℂ n i) d
  let F := (Scheme.Modules.pullback j).obj M
  have htop : j ⁻¹ᵁ U ≤ ⊤ := le_top
  have hr : q.app U (M.presheaf.map (homOfLE (le_top : U ≤ ⊤)).op t) =
      F.presheaf.map (homOfLE htop).op (QuotientTwistComparison.coordinateFrame j d i) := by
    have h := res_eta j M (le_top : U ≤ ⊤) t
    -- Both restrictions start at the full preimage of the top open.
    exact h.symm
  change q.app U (r • M.presheaf.map (homOfLE (le_top : U ≤ ⊤)).op t) = 0 ↔ _
  rw [Hom.app_smul, hr]
  let t' : Γ(F, j ⁻¹ᵁ U) :=
    F.presheaf.map (homOfLE htop).op (QuotientTwistComparison.coordinateFrame j d i)
  change (j.app U r : Γ(J.subscheme, j ⁻¹ᵁ U)) • t' = 0 ↔ j.app U r = 0
  have hinj : Function.Injective (fun c : Γ(J.subscheme, j ⁻¹ᵁ U) => c • t') :=
    ((QuotientTwistComparison.coordinateFrame_isFrameOn j d i) htop le_rfl).injective
  constructor
  · intro hz
    exact hinj (hz.trans (zero_smul Γ(J.subscheme, j ⁻¹ᵁ U) t').symm)
  · intro hz
    rw [hz, zero_smul Γ(J.subscheme, j ⁻¹ᵁ U) t']

private theorem polynomial_global_kernel {n d : ℕ}
    {J : (degreeProjectiveSpace n).left.IdealSheafData} {I : SaturatedIdeal n}
    (hIJ : ComplexProjPresents I J) (a : G[n] d) :
    let q := (pullbackPushforwardAdjunction J.subschemeι).unit.app (projectiveDegreeTwist n d)
    q.app ⊤ (ProjSpace.polynomialTwistingSection ℂ n d a) = 0 ↔ a.val ∈ I.ideal := by
  dsimp only
  let M := projectiveDegreeTwist n d
  let Q := (pushforward J.subschemeι).obj ((Scheme.Modules.pullback J.subschemeι).obj M)
  let q : M ⟶ Q := (pullbackPushforwardAdjunction J.subschemeι).unit.app M
  let x := ProjSpace.polynomialTwistingSection ℂ n d a
  have chart (i : Fin (n + 1)) :
      Q.presheaf.map (homOfLE (le_top : ProjSpace.standardOpen ℂ n i ≤ ⊤)).op (q.app ⊤ x) = 0 ↔
        testAt J.subschemeι d i a = 0 := by
    have hn := HodgeLean.Foundations.Algebraic.f5sheaf_hom_naturality_apply q
      (homOfLE (le_top : ProjSpace.standardOpen ℂ n i ≤ ⊤)) x
    rw [hn, ProjSpace.polynomialTwistingSection_restrict, ProjSpace.homogeneousTwistingLocalSection]
    exact chart_frame_kernel J i _
  have hmem : a ∈ equationSpace n I.ideal d ↔ ∀ i, testAt J.subschemeι d i a = 0 := by
    rw [equationSpace_eq_closedImmersionKernel hIJ d]
    exact mem_J_homogeneous J.subschemeι a.property
  constructor
  · intro h
    apply hmem.mpr
    intro i
    apply (chart i).mp
    rw [h, map_zero]
  · intro h
    apply (eq_of_forall_map_homOfLE_eq_and_exists_of_compatible Q
      (ProjSpace.twistingCover ℂ n) ⊤ (fun _ => le_top) (ProjSpace.iSup_twistingCover ℂ n).ge).1
    intro i
    rw [map_zero]
    exact (chart i.down).mpr (hmem.mp h i.down)

private theorem restriction_kernel_quasicoherent {n : ℕ}
    (J : (degreeProjectiveSpace n).left.IdealSheafData) (d : ℕ) :
    (kernel ((pullbackPushforwardAdjunction J.subschemeι).unit.app
      (projectiveDegreeTwist n d))).IsQuasicoherent := by
  let X := (degreeProjectiveSpace n).left
  let j := J.subschemeι
  let M := projectiveDegreeTwist n d
  let q : M ⟶ (pushforward j).obj ((Scheme.Modules.pullback j).obj M) :=
    (pullbackPushforwardAdjunction j).unit.app M
  haveI : (MonoidalCategory.tensorUnit X.Modules).IsQuasicoherent :=
    HodgeLean.Foundations.Curves.Picard.LineBundles.unit_isQuasicoherent X
  haveI : M.IsQuasicoherent :=
    (SheafOfModules.isQuasicoherent X.ringCatSheaf).prop_of_iso
      ((sheafOfModulesEquivalence X).functor.mapIso (MonoidalCategory.leftUnitor M))
      (ProjSpace.isQuasicoherent_tensor_twistingSheaf ℂ n
        (MonoidalCategory.tensorUnit X.Modules) d)
  haveI : ((Scheme.Modules.pullback j).obj M).IsQuasicoherent :=
    HilbertFibreIdentificationProofs.pullback_isQuasicoherent j M
  haveI : ((pushforward j).obj ((Scheme.Modules.pullback j).obj M)).IsQuasicoherent :=
    isQuasicoherent_affinePushforward j _
  exact isQuasicoherent_kernel q

theorem complexProj_kernel_counit_epi_iff_degreeEquationsSpan_aux {n : ℕ}
    {J : (degreeProjectiveSpace n).left.IdealSheafData} {I : SaturatedIdeal n}
    (hIJ : ComplexProjPresents I J) (d : ℕ) :
    let q := (pullbackPushforwardAdjunction J.subschemeι).unit.app (projectiveDegreeTwist n d)
    Epi ((pullbackPushforwardAdjunction (degreeProjectiveSpace n).hom).counit.app (kernel q)) ↔
      ComplexProjDegreeEquationsSpan I J d := by
  dsimp only
  let X := (degreeProjectiveSpace n).left
  let p := (degreeProjectiveSpace n).hom
  let j := J.subschemeι
  let M := projectiveDegreeTwist n d
  let q : M ⟶ (pushforward j).obj ((Scheme.Modules.pullback j).obj M) :=
    (pullbackPushforwardAdjunction j).unit.app M
  let K := kernel q
  let ε : (Scheme.Modules.pullback p).obj ((pushforward p).obj K) ⟶ K :=
    (pullbackPushforwardAdjunction p).counit.app K
  let U := ProjSpace.standardOpen ℂ n
  let hU (i : Fin (n + 1)) : IsAffineOpen (U i) :=
    Proj.isAffineOpen_basicOpen _ _ (ProjSpace.X_mem_one ℂ n i) Nat.one_pos
  haveI : IsProper p := inferInstanceAs (IsProper (ProjSpace.π ℂ n))
  haveI : K.IsQuasicoherent := restriction_kernel_quasicoherent J d
  haveI : ((pushforward p).obj K).IsQuasicoherent := pushforward_isQuasicoherent_of_qcqs p K
  haveI : ((Scheme.Modules.pullback p).obj ((pushforward p).obj K)).IsQuasicoherent :=
    HilbertFibreIdentificationProofs.pullback_isQuasicoherent p _
  have span_iff (i : Fin (n + 1)) :
      Function.Surjective (ε.app (U i)) ↔
        J.ideal ⟨U i, hU i⟩ = Ideal.span {z | ∃ a : G[n] d,
          a.val ∈ I.ideal ∧ ProjSpace.homogeneousRatioSection ℂ n d a i = z} := by
    let t := M.presheaf.map (homOfLE (le_top : U i ≤ ⊤)).op
      (tensorPowSection (ProjSpace.twistingCoordinateSection ℂ n i) d)
    let frame : Γ(X, U i) ≃ₗ[Γ(X, U i)] Γ(M, U i) :=
      LinearEquiv.ofBijective (LinearMap.toSpanSingleton _ _ t)
        (((ProjSpace.isFrameOn_twistingCoordinateSection ℂ n i).tensorPowSection_monoidalV2 d)
          (le_top : U i ≤ ⊤) le_rfl)
    let c : Γ(K, U i) →ₗ[Γ(X, U i)] Γ(X, U i) :=
      frame.symm.toLinearMap.comp ((kernel.ι q).val.app (op (U i))).hom
    have hc (y : Γ(K, U i)) (r : Γ(X, U i)) :
        c y = r ↔ (kernel.ι q).app (U i) y = r • t :=
      frame.symm_apply_eq
    have hcinj : Function.Injective c :=
      frame.symm.injective.comp ((Hom.mono_iff_injective (kernel.ι q)).mp inferInstance (U i))
    have hchart : c.range = (J.ideal ⟨U i, hU i⟩ : Submodule Γ(X, U i) Γ(X, U i)) := by
      ext r
      change (∃ y, c y = r) ↔ r ∈ J.ideal ⟨U i, hU i⟩
      rw [← J.ker_subschemeι_app ⟨U i, hU i⟩, RingHom.mem_ker]
      exact (exists_congr (fun y => hc y r)).trans
        ((kernel_app_range q (U i) (r • t)).trans (chart_frame_kernel J i r))
    have hpolys (s : Γ(K, ⊤)) (a : G[n] d)
        (hs : (kernel.ι q).app ⊤ s = ProjSpace.polynomialTwistingSection ℂ n d a) :
        c (K.presheaf.map (homOfLE (le_top : U i ≤ ⊤)).op s) =
          ProjSpace.homogeneousRatioSection ℂ n d a i := by
      apply (hc _ _).mpr
      have hn := HodgeLean.Foundations.Algebraic.f5sheaf_hom_naturality_apply (kernel.ι q)
        (homOfLE (le_top : U i ≤ ⊤)) s
      rw [← hn, hs]
      exact ProjSpace.polynomialTwistingSection_restrict ℂ n d a i
    let S := Set.range (fun s : Γ(K, ⊤) =>
      K.presheaf.map (homOfLE (le_top : U i ≤ ⊤)).op s)
    have hS : c '' S = {z | ∃ a : G[n] d, a.val ∈ I.ideal ∧
        ProjSpace.homogeneousRatioSection ℂ n d a i = z} := by
      ext z
      constructor
      · rintro ⟨_, ⟨s, rfl⟩, hz⟩
        obtain ⟨a, ha⟩ := (projectiveTwistSectionEquiv ℂ n d).surjective
          ((kernel.ι q).app ⊤ s)
        rw [projectiveTwistSectionEquiv_apply] at ha
        have hI := (polynomial_global_kernel hIJ a).mp
          ((kernel_app_range q ⊤ _).mp ⟨s, ha.symm⟩)
        rw [hpolys s a ha.symm] at hz
        exact ⟨a, hI, hz⟩
      · rintro ⟨a, ha, rfl⟩
        obtain ⟨s, hs⟩ := (kernel_app_range q ⊤ _).mpr ((polynomial_global_kernel hIJ a).mpr ha)
        exact ⟨_, ⟨s, rfl⟩, hpolys s a hs⟩
    change Function.Surjective (ε.val.app (op (U i))).hom ↔ _
    rw [← LinearMap.range_eq_top, counit_chart_range p K (U i) (hU i)]
    change Submodule.span Γ(X, U i) S = ⊤ ↔ _
    rw [← (Submodule.map_injective_of_injective (f := c) hcinj).eq_iff, Submodule.map_span,
      Submodule.map_top, hS, hchart]
    constructor <;> intro h <;> exact h.symm
  change Epi ε ↔ ComplexProjDegreeEquationsSpan I J d
  constructor
  · intro h i
    letI : Epi ε := h
    exact (span_iff i).mp (Hom.app_surjective_of_epi_of_isAffineOpen ε (U i) (hU i))
  · intro h
    apply epi_of_epi_over_cover ε (ProjSpace.twistingCover ℂ n) (ProjSpace.iSup_twistingCover ℂ n)
    intro i
    exact epi_over_of_surjective_app ε (U i.down) (hU i.down) ((span_iff i.down).mpr (h i.down))

#print axioms complexProj_kernel_counit_epi_iff_degreeEquationsSpan_aux

private theorem ratio_mul {n e k : ℕ} (i : Fin (n + 1)) (a : G[n] e) (b : G[n] k)
    (h : a.val * b.val ∈ G[n] (e + k)) :
    ProjSpace.homogeneousRatioSection ℂ n (e + k) ⟨a.val * b.val, h⟩ i =
      ProjSpace.homogeneousRatioSection ℂ n e a i *
        ProjSpace.homogeneousRatioSection ℂ n k b i := by
  unfold ProjSpace.homogeneousRatioSection
  rw [← map_mul]
  apply congrArg (Proj.awayToSection (G[n]) (X i)).hom
  apply HomogeneousLocalization.val_injective
  rw [HomogeneousLocalization.val_mul, Away.val_mk, Away.val_mk, Away.val_mk,
    Localization.mk_mul]
  congr 1
  ext : 1
  exact pow_add (X i) e k

private theorem ratio_mul_of_degree {n e k d : ℕ} (i : Fin (n + 1))
    (a : G[n] e) (b : G[n] k) (hd : e + k = d) (h : a.val * b.val ∈ G[n] d) :
    ProjSpace.homogeneousRatioSection ℂ n d ⟨a.val * b.val, h⟩ i =
      ProjSpace.homogeneousRatioSection ℂ n e a i *
        ProjSpace.homogeneousRatioSection ℂ n k b i := by
  subst d
  exact ratio_mul i a b h

private theorem ratio_raise {n e d : ℕ} (i : Fin (n + 1)) (a : G[n] e)
    (h : X i ^ (d - e) * a.val ∈ G[n] d) (he : e ≤ d) :
    ProjSpace.homogeneousRatioSection ℂ n d ⟨X i ^ (d - e) * a.val, h⟩ i =
      ProjSpace.homogeneousRatioSection ℂ n e a i := by
  unfold ProjSpace.homogeneousRatioSection
  apply congrArg (Proj.awayToSection (G[n]) (X i)).hom
  apply HomogeneousLocalization.val_injective
  rw [Away.val_mk, Away.val_mk, Localization.mk_eq_mk_iff, Localization.r_iff_exists]
  refine ⟨1, ?_⟩
  simp only [Submonoid.coe_mul, Submonoid.coe_one, SubmonoidClass.coe_pow, one_mul, mul_one]
  conv_rhs => rw [← Nat.sub_add_cancel he, pow_add]
  exact (mul_left_comm (X i ^ e) (X i ^ (d - e)) a.val).trans
    (mul_assoc (X i ^ (d - e)) (X i ^ e) a.val).symm

private theorem ratio_mem_of_bounded_generation {n d k : ℕ}
    (I : Ideal (MvPolynomial (Fin (n + 1)) ℂ))
    (hgen : I = Ideal.span {a | a ∈ I ∧ ∃ e ≤ d, a.IsHomogeneous e})
    (i : Fin (n + 1)) (a : G[n] k) (ha : a.val ∈ I) :
    ProjSpace.homogeneousRatioSection ℂ n k a i ∈
      Ideal.span {z | ∃ b : G[n] d,
        b.val ∈ I ∧ ProjSpace.homogeneousRatioSection ℂ n d b i = z} := by
  let L : Ideal Γ(Proj (G[n]), ProjSpace.standardOpen ℂ n i) :=
    Ideal.span {z | ∃ b : G[n] d,
      b.val ∈ I ∧ ProjSpace.homogeneousRatioSection ℂ n d b i = z}
  let S : Set (MvPolynomial (Fin (n + 1)) ℂ) :=
    {a | a ∈ I ∧ ∃ e ≤ d, a.IsHomogeneous e}
  have hproj (v : MvPolynomial (Fin (n + 1)) ℂ) (hv : v ∈ Ideal.span S) :
      ∀ r : MvPolynomial (Fin (n + 1)) ℂ,
        ProjSpace.homogeneousRatioSection ℂ n k (DirectSum.decompose (G[n]) (r * v) k) i ∈ L := by
    change v ∈ Submodule.span _ S at hv
    induction hv using Submodule.span_induction with
    | mem v hv =>
      intro r
      obtain ⟨hvI, e, hed, hve⟩ := hv
      let b : G[n] e := ⟨v, hve⟩
      have hraise : X i ^ (d - e) * v ∈ G[n] d := by
        apply (mem_homogeneousSubmodule d _).mpr
        simpa only [Nat.sub_add_cancel hed] using
          (isHomogeneous_X_pow i (d - e) : (X i ^ (d - e) :
            MvPolynomial (Fin (n + 1)) ℂ).IsHomogeneous (d - e)).mul hve
      have hb : ProjSpace.homogeneousRatioSection ℂ n e b i ∈ L := by
        rw [← ratio_raise i b hraise hed]
        exact Ideal.subset_span ⟨⟨_, hraise⟩, I.mul_mem_left _ hvI, rfl⟩
      by_cases hek : e ≤ k
      · let c := DirectSum.decompose (G[n]) r (k - e)
        have hgrade : c.val * v ∈ G[n] k := by
          simpa only [Nat.sub_add_cancel hek] using SetLike.mul_mem_graded c.property hve
        have hc : DirectSum.decompose (G[n]) (r * v) k = ⟨c.val * v, hgrade⟩ :=
          Subtype.ext (DirectSum.coe_decompose_mul_of_right_mem_of_le (G[n]) hve hek)
        rw [hc, ratio_mul_of_degree i c b (Nat.sub_add_cancel hek) hgrade]
        exact L.mul_mem_left _ hb
      · have hz : DirectSum.decompose (G[n]) (r * v) k = 0 :=
          Subtype.ext (DirectSum.coe_decompose_mul_of_right_mem_of_not_le (𝒜 := G[n]) hve hek)
        rw [hz, ProjSpace.homogeneousRatioSection_zero]
        exact L.zero_mem
    | zero =>
      intro r
      rw [mul_zero, DirectSum.decompose_zero, DirectSum.zero_apply,
        ProjSpace.homogeneousRatioSection_zero]
      exact L.zero_mem
    | add v w _ _ hv hw =>
      intro r
      rw [mul_add, DirectSum.decompose_add, DirectSum.add_apply,
        ProjSpace.homogeneousRatioSection_add]
      exact L.add_mem (hv r) (hw r)
    | smul c v _ hv =>
      intro r
      change ProjSpace.homogeneousRatioSection ℂ n k
        (DirectSum.decompose (G[n]) (r * (c * v)) k) i ∈ L
      rw [← mul_assoc]
      exact hv (r * c)
  have hv : a.val ∈ Ideal.span S := hgen ▸ ha
  have hs := hproj a.val hv 1
  rw [one_mul, show DirectSum.decompose (G[n]) a.val k = a from
    Subtype.ext (DirectSum.decompose_of_mem_same (G[n]) a.property)] at hs
  exact hs

theorem complexProj_degreeEquationsSpan_of_generation_aux {n : ℕ}
    {J : (degreeProjectiveSpace n).left.IdealSheafData} {I : SaturatedIdeal n}
    (hIJ : ComplexProjPresents I J) (d : ℕ)
    (hgen : I.ideal = Ideal.span {a | a ∈ I.ideal ∧ ∃ e ≤ d, a.IsHomogeneous e}) :
    ComplexProjDegreeEquationsSpan I J d := by
  intro i
  rw [hIJ i]
  apply le_antisymm
  · apply Ideal.span_le.mpr
    rintro _ ⟨k, a, ha, rfl⟩
    exact ratio_mem_of_bounded_generation I.ideal hgen i a ha
  · apply Ideal.span_le.mpr
    rintro _ ⟨a, ha, rfl⟩
    exact Ideal.subset_span ⟨d, a, ha, rfl⟩

#print axioms complexProj_degreeEquationsSpan_of_generation_aux

theorem complexProj_kernel_counit_epi_of_native_regularity_aux {n : ℕ}
    {J : (degreeProjectiveSpace n).left.IdealSheafData} {I : SaturatedIdeal n}
    (hIJ : ComplexProjPresents I J) (m : ℕ)
    (hreg : ∀ i : ℕ, 0 < i → Subsingleton
      (GradedModule.H ((idealCechModule n I.ideal).shift ((m : ℤ) - i)) i))
    (d : ℕ) (hd : m ≤ d) :
    let q := (pullbackPushforwardAdjunction J.subschemeι).unit.app (projectiveDegreeTwist n d)
    Epi ((pullbackPushforwardAdjunction (degreeProjectiveSpace n).hom).counit.app (kernel q)) := by
  apply (complexProj_kernel_counit_epi_iff_degreeEquationsSpan_aux hIJ d).mpr
  apply complexProj_degreeEquationsSpan_of_generation_aux hIJ d
  have hm := native_regularity_generates_aux n I.ideal I.homogeneous I.saturated m hreg
  apply le_antisymm
  · calc
      I.ideal = Ideal.span {a | a ∈ I.ideal ∧ ∃ e ≤ m, a.IsHomogeneous e} := hm
      _ ≤ _ := by
        apply Ideal.span_mono
        intro a ha
        obtain ⟨haI, e, he, hh⟩ := ha
        exact ⟨haI, e, he.trans hd, hh⟩
  · exact Ideal.span_le.mpr (fun _ ha => ha.1)

#print axioms complexProj_kernel_counit_epi_of_native_regularity_aux

end HodgeLean.Foundations.Library.Hilbert.ComplexProjKernelEvaluationProofs
