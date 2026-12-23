module

public import HodgeLean.Foundations.Program.G34Native.Assembly.G34RetainedCubicDefs

import HodgeLean.Foundations.Library.BaseChange.CechSchemeIsoTransport
import HodgeLean.Foundations.Library.BaseChange.FiniteProjectiveSpaceH0
import HodgeLean.Foundations.Library.BaseChange.ProjectiveSpaceUnit
import HodgeLean.Foundations.Library.Curves.Picard.Families.ClosedKernelIso
import HodgeLean.Foundations.Library.Hilbert.GeometricFibrePointIndependence
import HodgeLean.Foundations.Library.Hilbert.ProjectiveFibreEulerField
import HodgeLean.Ported.FLT.Theorems.Thm_AlgebraicGeometry_OModulePresheaf_eulerChar_ofModules_eq_of_iso
import HodgeLean.Ported.FLT.Theorems.Thm_AlgebraicGeometry_OModulePresheaf_finrank_sections_eq_eulerChar_of_iso_of_forall_subsingleton_HSucc
import HodgeLean.Ported.FLT.Theorems.Thm_AlgebraicGeometry_Polarisation_subsingleton_HSucc_of_closedImmersionBySections_of_isAlgClosed
import HodgeLean.Ported.FLT.Theorems.Thm_AlgebraicGeometry_Scheme_Modules_exists_forall_subsingleton_HSucc_tensorObj_tensorPow_of_isFinite_toProj_monoidalV2
import HodgeLean.Ported.FLT.Theorems.Thm_AlgebraicGeometry_Scheme_Modules_geomFibreH0Finrank_id_eq_finrank_sections
import HodgeLean.Ported.FLT.Theorems.Thm_GoodReductionJacobian_AbelianSchemePropertyBundle_exists_forall_eulerChar_tensorPow_eq_mul_pow
import HodgeLean.Ported.FLT.Theorems.Thm_GoodReductionJacobian_AbelianSchemePropertyBundle_exists_orderedAffineCover_card_eq
import HodgeLean.Ported.FLT.Theorems.Thm_GoodReductionJacobian_RelativeGroupLaw_smoothOfRelativeDimension_of_forall_topologicalKrullDim_eq
import HodgeLean.Ported.NYLL.SchemeTheory.Modules.Tensor.InvertibleCoherence
import HodgeLean.Ported.NYLL.SchemeTheory.Modules.Tensor.TensorPowerComparison

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open AlgebraicGeometry.Scheme.Modules
open HodgeLean.Foundations.Curves.Picard.Families (Product closed_kernel_iso)
open HodgeLean.Foundations.Library.Hilbert
open HodgeLean.Foundations.Program.G34Native.BoundaryPeriodTorus (graphCubeFrameAt)
open HodgeLean.Papers
open MonoidalCategory GoodReductionJacobian
open scoped BigOperators

attribute [local instance] MvPolynomial.gradedAlgebra
open HodgeLean.Foundations.Program.G34Native.G34RetainedCubic

namespace HodgeLean.Foundations.Program.G34Native.G34RetainedCubic.G34RetainedCubicPolynomialProofs

local notation "ComplexBase" =>
  Over.mk (Spec.map (CommRingCat.ofHom (algebraMap ℂ ℂ)))

set_option maxHeartbeats 400000 in
private theorem framed_sections_eventually {n N : ℕ}
    (F : FramedPolarisedAbelianScheme 8 G34PaperModuliA2W.g34N n ℂ)
    (j : F.A ⟶ (degreeProjectiveSpace N).left) [IsClosedImmersion j]
    (hj : j ≫ (degreeProjectiveSpace N).hom = F.f) :
    ∃ B : ℕ, ∀ d ≥ B,
      Module.Finite Γ(Spec ↧ℂ, ⊤) Γ((pushforward F.f).obj (F.pol.tensorPow d), ⊤) ∧
      (Module.finrank Γ(Spec ↧ℂ, ⊤) Γ((pushforward F.f).obj (F.pol.tensorPow d), ⊤) : ℚ) =
        retainedCubicPolynomial.eval (d : ℚ) := by
  let : IsClosedImmersion F.frame.toProj := F.frame_isClosedImmersion
  let : IsProper F.f := F.bundle.proper
  let : Smooth F.f := F.bundle.smooth
  let : SmoothOfRelativeDimension 8 F.f :=
    GoodReductionJacobian.RelativeGroupLaw.smoothOfRelativeDimension_of_forall_topologicalKrullDim_eq
      F.L 8 F.dim_fibre
  obtain ⟨K, _⟩ :=
    GoodReductionJacobian.AbelianSchemePropertyBundle.exists_orderedAffineCover_card_eq ℂ F.f F.bundle 8
  obtain ⟨χ, hχ⟩ :=
    GoodReductionJacobian.AbelianSchemePropertyBundle.exists_forall_eulerChar_tensorPow_eq_mul_pow
      ℂ F.f F.L F.comm F.bundle 8 K F.pol F.pol_isInvertible
  have hv1 := fun i =>
    Polarisation.subsingleton_HSucc_of_closedImmersionBySections_of_isAlgClosed
      ℂ F.f F.L F.bundle F.pol F.pol_isInvertible F.pol_veryAmple K i
  have hr1 := OModulePresheaf.finrank_sections_eq_eulerChar_of_iso_of_forall_subsingleton_HSucc
    F.f F.pol F.pol (Iso.refl _) K hv1
  have hprod : (∏ i : Fin 8, G34PaperModuliA2W.g34Delta i) = 3 ^ 8 := by
    simp [G34PaperModuliA2W.g34Delta]
  have hfirstRank : geomFibreH0Finrank F.f F.pol ℂ (RingHom.id ℂ) = 3 ^ 8 :=
    (F.pol_finrank ℂ (RingHom.id ℂ)).trans (G34PaperModuliA2W.g34Delta_prod.symm.trans hprod)
  have hfirst := (congrArg (fun m : ℕ => (m : ℤ))
    (hfirstRank.symm.trans
      (geomFibreH0Finrank_id_eq_finrank_sections ℂ F.f F.pol F.pol_isInvertible))).trans hr1
  have hχ₁ : χ = (3 ^ 8 : ℤ) := by
    calc
      χ = χ * (1 : ℤ) ^ 8 := by rw [one_pow, mul_one]
      _ = (OModulePresheaf.ofModules F.f (F.pol.tensorPow 1)).eulerChar K := (hχ 1).symm
      _ = (OModulePresheaf.ofModules F.f F.pol).eulerChar K :=
        OModulePresheaf.eulerChar_ofModules_eq_of_iso F.f _ _ (tensorPowOneIso _) K
      _ = (3 ^ 8 : ℤ) := by exact_mod_cast hfirst.symm
  obtain ⟨B, hB⟩ := exists_forall_subsingleton_HSucc_tensorObj_tensorPow_of_isFinite_toProj_monoidalV2
    ℂ F.f F.pol F.pol_isInvertible _ F.frame (inferInstanceAs (IsFinite F.frame.toProj))
    (𝟙_ F.A.Modules) (isInvertible_unit F.A)
  refine ⟨B, fun d hd => ?_⟩
  let M := F.pol.tensorPow d
  let unitor : (𝟙_ F.A.Modules ⊗ M : F.A.Modules) ≅ M := λ_ M
  have hVan := hB d hd K
  have hRank := OModulePresheaf.finrank_sections_eq_eulerChar_of_iso_of_forall_subsingleton_HSucc
    F.f (𝟙_ F.A.Modules ⊗ M) M unitor.symm K hVan
  rw [OModulePresheaf.eulerChar_ofModules_eq_of_iso F.f _ _ unitor K, hχ d, hχ₁] at hRank
  let := isQuasicoherent_unit_module F.A
  let := isFiniteType_unit_module F.A
  let : M.IsQuasicoherent := (SheafOfModules.isQuasicoherent F.A.ringCatSheaf).prop_of_iso
    unitor (F.pol_isInvertible.isQuasicoherent_tensorPow (𝟙_ F.A.Modules) d)
  let : M.IsFiniteType := SheafOfModules.IsFiniteType.of_iso unitor
    (F.pol_isInvertible.isFiniteType_tensorPow (𝟙_ F.A.Modules) d)
  have hFin : Module.Finite ℂ (sectionModuleOverBase F.f M ⊤) :=
    Eq.mp (congrArg (fun f : F.A ⟶ Spec ↧ℂ => Module.Finite ℂ (sectionModuleOverBase f M ⊤)) hj)
      (ProjSpace.finite_globalSections_of_finite_map ℂ N j M)
  refine ⟨(GeometricFibrePointIndependence.sectionsOverSpec_finite_iff F.f M).mpr hFin, ?_⟩
  rw [ProjectiveFibreEulerField.sectionsOverSpec_finrank_eq,
    retainedCubicPolynomial, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X]
  exact_mod_cast hRank

set_option maxHeartbeats 400000 in
theorem retainedCubic_hasGeometricHilbertPolynomial_aux
    {n : ℕ} (_hn : 3 ≤ n)
    {b : wtr_Domain 4} (W : TopologicalSpace.Opens (graphCubeFrameAt b).domain)
    (_hcenter : (⟨b, (graphCubeFrameAt b).center_mem⟩ : (graphCubeFrameAt b).domain) ∈ W)
    (F : W → FramedPolarisedAbelianScheme 8 G34PaperModuliA2W.g34N n ℂ)
    (_hTheta : ∀ w, (F w).IsThetaAdapted G34PaperModuliA2W.g34Delta G34PaperModuliA2W.g34FrameIndex)
    (e : ∀ w : W, Over.mk (F w).f ≅ (boundary_g34_universalFamily.univ w.val.val).X)
    (hLine : ∀ w : W, Nonempty
      (((Scheme.Modules.pullback ((e w).hom.left ≫ retainedCubicImmersion w.val)).obj
        (ProjSpace.twistingSheaf ℂ (graphCubeFrameAt b).n)) ≅ (F w).pol)) :
    ∀ w : W, HasGeometricHilbertPolynomial
      (degreeProjectiveSpace (graphCubeFrameAt b).n) ComplexBase
      (projectiveDegreeTwist (graphCubeFrameAt b).n) retainedCubicPolynomial (retainedCubicIdeal w.val) := by
  intro w
  let N := (graphCubeFrameAt b).n
  let X := degreeProjectiveSpace N
  let ι := retainedCubicImmersion w.val
  let j := (e w).hom.left ≫ ι
  have hι : ι ≫ X.hom = (boundary_g34_universalFamily.univ w.val.val).X.hom := by
    change (((graphCubeFrameAt b).chart.2.2 w.val).choose ≫
      (ProjSpace.projectiveSpaceIso ℂ N).hom) ≫ ProjSpace.π ℂ N = _
    rw [Category.assoc, ProjSpace.projectiveSpaceIso_hom_π]
    exact ((graphCubeFrameAt b).chart.2.2 w.val).choose_spec.2.1
  have hj : j ≫ X.hom = (F w).f := by
    rw [show j = (e w).hom.left ≫ ι from rfl, Category.assoc, hι]
    exact Over.w (e w).hom
  have : IsClosedImmersion ι := by
    change IsClosedImmersion (((graphCubeFrameAt b).chart.2.2 w.val).choose ≫
      (ProjSpace.projectiveSpaceIso ℂ N).hom)
    let := ((graphCubeFrameAt b).chart.2.2 w.val).choose_spec.1
    infer_instance
  have : IsIso (e w).hom.left := inferInstanceAs (IsIso ((Over.forget _).map (e w).hom))
  have : IsClosedImmersion j := inferInstanceAs (IsClosedImmersion ((e w).hom.left ≫ ι))
  obtain ⟨B, hB⟩ := framed_sections_eventually (F w) j hj
  obtain ⟨ξ⟩ := hLine w
  let r := pullback.fst X.hom (ComplexBase).hom
  let p := pullback.snd X.hom (ComplexBase).hom
  let H := retainedCubicIdeal w.val
  have hbase : (ComplexBase).hom = 𝟙 (Spec ↧ℂ) := by
    change Spec.map (CommRingCat.ofHom (algebraMap ℂ ℂ)) = _
    rw [show CommRingCat.ofHom (algebraMap ℂ ℂ) = 𝟙 (CommRingCat.of ℂ) from rfl, Spec.map_id]
  have : IsIso (ComplexBase).hom := hbase.symm ▸ (Iso.refl (Spec ↧ℂ)).isIso_hom
  have : IsIso r := inferInstanceAs (IsIso (pullback.fst X.hom (ComplexBase).hom))
  let jH := j ≫ (asIso r).inv
  have : IsClosedImmersion jH := inferInstanceAs (IsClosedImmersion (j ≫ (asIso r).inv))
  have hker : jH.ker = H :=
    (closed_kernel_iso j (asIso r)).trans (congrArg (fun I => I.comap r)
      (Scheme.Hom.ker_comp_of_isIso (e w).hom.left ι))
  obtain ⟨α, hα⟩ : ∃ α : (F w).A ≅ H.subscheme, α.hom ≫ H.subschemeι = jH := by
    rw [← hker]
    exact ⟨asIso jH.toImage, jH.toImage_imageι⟩
  have hr : α.hom ≫ (H.subschemeι ≫ r) = j := by
    rw [← Category.assoc, hα]
    change (j ≫ (asIso r).inv) ≫ (asIso r).hom = j
    rw [Category.assoc, Iso.inv_hom_id, Category.comp_id]
  have hpr : r ≫ X.hom = p :=
    pullback.condition.trans ((congrArg (p ≫ ·) hbase).trans (Category.comp_id p))
  have hp : α.hom ≫ (H.subschemeι ≫ p) = (F w).f := by
    calc
      α.hom ≫ (H.subschemeι ≫ p) = (α.hom ≫ (H.subschemeι ≫ r)) ≫ X.hom := by
        rw [← hpr]
        simp only [Category.assoc]
      _ = (F w).f := by rw [hr, hj]
  have hC : FibreHasHilbertPolynomial X (projectiveDegreeTwist N) retainedCubicPolynomial
      ℂ (ComplexBase).hom H := by
    refine ⟨B, fun d hd => ?_⟩
    let M := (Scheme.Modules.pullback (H.subschemeι ≫ r)).obj (projectiveDegreeTwist N d)
    let θ : (Scheme.Modules.pullback α.hom).obj M ≅ (F w).pol.tensorPow d :=
      (pullbackComp α.hom (H.subschemeι ≫ r)).app _ ≪≫
      (pullbackCongr hr).app _ ≪≫
      pullbackTensorPowIso j (ProjSpace.twistingSheaf ℂ N) d ≪≫ tensorPowMapIso ξ d
    let v := (pushforward (H.subschemeι ≫ p)).mapIso
        (CechSchemeIsoTransport.isoPushforwardOfPullbackIso α M θ) ≪≫
      (pushforwardComp α.hom (H.subschemeι ≫ p)).app _ ≪≫ (pushforwardCongr hp).app _
    let ev := (SheafOfModules.evaluation (Spec ↧ℂ).ringCatSheaf (Opposite.op ⊤)).mapIso
      ((sheafOfModulesEquivalence (Spec ↧ℂ)).functor.mapIso v)
    obtain ⟨hf, hRank⟩ := hB d hd
    let transport : Γ((pushforward (H.subschemeι ≫ p)).obj M, ⊤) ≃ₗ[Γ(Spec ↧ℂ, ⊤)]
        Γ((pushforward (F w).f).obj ((F w).pol.tensorPow d), ⊤) := ev.toLinearEquiv
    let := hf
    exact ⟨Module.Finite.equiv transport.symm,
      (congrArg (fun k : ℕ => (k : ℚ)) transport.finrank_eq).trans hRank⟩
  apply (hasGeometricHilbertPolynomial_iff_fibre X ComplexBase _ _ H).mpr
  intro K _ _ s t
  let : Algebra ℂ K := (Spec.preimage s).hom.toAlgebra
  have hs : Spec.map (CommRingCat.ofHom (algebraMap ℂ K)) = s := Spec.map_preimage s
  have hc : Spec.map (CommRingCat.ofHom (algebraMap ℂ K)) ≫ (ComplexBase).hom = s := by
    rw [hbase, Category.comp_id, hs]
  have ht : t = Over.homMk (Spec.map (CommRingCat.ofHom (algebraMap ℂ K))) hc := by
    apply Over.OverMorphism.ext
    change t.left = Spec.map (CommRingCat.ofHom (algebraMap ℂ K))
    calc
      t.left = t.left ≫ (ComplexBase).hom :=
        ((congrArg (t.left ≫ ·) hbase).trans (Category.comp_id t.left)).symm
      _ = s := Over.w t
      _ = _ := hs.symm
  rw [ht]
  exact (GeometricFibrePointIndependence.fibreHasHilbertPolynomial_fieldExtension_iff N
    retainedCubicPolynomial (ComplexBase).hom s hc H).mpr hC

#print axioms framed_sections_eventually
#print axioms retainedCubic_hasGeometricHilbertPolynomial_aux

end HodgeLean.Foundations.Program.G34Native.G34RetainedCubic.G34RetainedCubicPolynomialProofs
