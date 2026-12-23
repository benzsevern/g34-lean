module

public import HodgeLean.Foundations.Program.G34Native.Assembly.G34PaperHmwcFramedDefs
public import HodgeLean.Foundations.Library.Families.WeilAnalyticGeneratorClassStepsDefs
public import HodgeLean.Foundations.CupProductOfNatural
public import HodgeLean.Adapters.AbelianEndomorphismsDefs
public import HodgeLean.Adapters.AbelianHomPullbackDefs
public import HodgeLean.Foundations.Program.G34Native.Assembly.G34PaperHmwcContinuityDefs
public import HodgeLean.Foundations.Library.Families.WeilAnalyticGeneratorClassSteps
import HodgeLean.Adapters.AbelianHomPullback
import HodgeLean.Adapters.AbelianHomPullbackDegrees
import HodgeLean.Foundations.Motives.CorrespondenceHomPullbackSheafComparison
import HodgeLean.Foundations.Program.CompensationProductLinear
import HodgeLean.Foundations.Program.G34Native.Assembly.G34NativeJoint
import HodgeLean.Foundations.Program.G34Native.Assembly.G34HModFamilyIsoDefs
import HodgeLean.Foundations.Program.G34Native.Assembly.G34PaperModuliU4cPointed
import HodgeLean.Foundations.Program.G34Native.Assembly.G34PaperHmwcContinuitySteps
import HodgeLean.Adapters.AbelianEndomorphisms2
import HodgeLean.Foundations.Library.Families.FLTAbelianSchemeAdapter
import HodgeLean.Foundations.Uniformization
import HodgeLean.Foundations.DivisorClassHodgePeriods
import HodgeLean.Foundations.Program.G34Native.Assembly.G34PaperHmwcContinuityCubicChernPairingProofs

/-! # HMWC unit P8a: the class-level steps of the transported generator (bodies)

Bodies of `G34PaperHmwcFramedClassSteps`. Filled: `graphCubicLineClass_eq_smul_pol_aux` (the value
step of the split of `polarisationClass_of_framedCubicAt_aux`: the class of the cubic chart line is
`3 • ((F).univ m).pol`, from `graphCubicLine_chernPairing` and the period pair of the model
polarisation, through `spec_bh4_periodPair_ext`); its naturality step is the library statement
`WeilAnalyticGeneratorClassSteps.polarisationClass_eq_homPullback_of_iso`;
`polarisationClass_of_framedCubicAt_aux` (from those two steps),
`transportedGenerator_classRosatiSkew_aux` (the universal Rosati field `wtr_PolarizedWeil.rosati`,
transported along `e^*` with `spec_homPullback_eq_cupWedgeEquiv` and `cp_contract_map`) and
`transportedGenerator_lieTrace_aux` (the dimension through the homeomorphism `e.hom.left` and
`two_mul_dim_eq`; the trace through the trace-zero Lie action of the J4 root generator
`G34RetainedCubic.jointGraph_exists_nativeGenerator`, equal to `u` by
`pointed_hom_ext_of_homPullback`, conjugated by the analytic representations of `e`). -/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory NeronModelInfra GoodReductionJacobian TopologicalSpace
open HodgeLean.Papers HodgeLean.RealDefs HodgeLean.Foundations HodgeLean.Adapters
open HodgeLean.Foundations.Program HodgeLean.Foundations.Analytic
open HodgeLean.Foundations.Library.Families.WeilAnalyticGeneratorClassSteps
open scoped CategoryTheory.MonObj

namespace HodgeLean.Foundations.Program.G34Native.G34PaperHmwcFramedClassStepsProofs

open G34PaperModuliA2W G34PaperHmwc G34HModForgetFrameCarrier

local notation "B" => wtr_Domain 4
local notation "F" => boundary_g34_universalFamily
local notation "Λ" => weil_period_Lattice (Fin 4 ⊕ Fin 4)

-- Unifying the polarisation of the model fibre with its lattice class needs the deeper
-- recursion limit, as for `graphChernPairing` below.
set_option maxRecDepth 4096 in
/-- On a fibre of the model family `weil_period_fibre 3 1`, the polarisation class evaluates on
the integrally marked periods to the integral form `weil_period_E (weil_period_diag 3 1)`. -/
private theorem periodPair_pol_of_model (P : B → wtr_Variety 4)
    (hP : P = weil_period_fibre 3 1 (by norm_num)) (m : B) (l v : Λ) :
    bh4_periodPair (P m).X (weilPeriodIntegralMarking 3 1 (by norm_num) P hP m l)
      (weilPeriodIntegralMarking 3 1 (by norm_num) P hP m v) (P m).pol =
      (weil_period_E (weil_period_diag 3 1) l v : ℚ) := by
  subst hP
  let e := weilPeriodIntegralMarking 3 1 (by norm_num) (weil_period_fibre 3 1 (by norm_num)) rfl m
  refine (dcp_periodPair_latticeClassHQ _ _ (fun x ↦ ?_) _ _).trans ?_
  · exact weil_period_E_alternating (weil_period_diag 3 1) (e.symm x)
  · change ((weil_period_E (weil_period_diag 3 1) (e.symm (e l)) (e.symm (e v)) : ℤ) : ℚ) = _
    rw [AddEquiv.symm_apply_apply, AddEquiv.symm_apply_apply]

-- Unfolding `graphChernPairing` needs the deeper recursion limit, as in
-- `G34PaperHmwcContinuityCubicAgreementProofs.graphChernPairing_eq_periodPair`.
set_option maxRecDepth 4096 in
/-- The marked Chern pairing of a line on the universal fibre, written through its class. -/
private theorem periodPair_eq_graphChernPairing (m : B)
    (L : Curves.Picard.LineBundles.Line ((F).univ m).X.left) (l v : Λ) :
    bh4_periodPair ((F).univ m).X
        (weilPeriodIntegralMarking 3 1 (by norm_num) (F).univ boundary_g34_universalFamily_fibres m l)
        (weilPeriodIntegralMarking 3 1 (by norm_num) (F).univ boundary_g34_universalFamily_fibres m v)
        (LefschetzOneOne.rationalChernClass ((F).univ m).X
          (LefschetzOneOne.StageTwo.framePicardMap ((F).univ m).X
            (LefschetzOneOne.StageTwo.analyticLineClass ((F).univ m).X
              (LefschetzOneOne.StageTwo.AnalyticPullback.analytifiedLine ((F).univ m).X L)))) =
      G34PaperHmwcContinuity.graphChernPairing m L l v := by
  unfold G34PaperHmwcContinuity.graphChernPairing
  rfl

/-- Value step of `polarisationClass_of_framedCubicAt_aux`: the rational Chern class of the cubic
chart line `graphCubicLine m` on the universal fibre is `3` times the universal class
`((F).univ m).pol`. Both evaluate on the marked periods to multiples of the same integral form:
`3 E` by `graphCubicLine_chernPairing`, and `E` by `periodPair_pol_of_model`; ordered period pairs
detect a degree-two class (`spec_bh4_periodPair_ext`). -/
theorem graphCubicLineClass_eq_smul_pol_aux (m : B) :
    ∃ q : ℚ, q ≠ 0 ∧ LefschetzOneOne.rationalChernClass ((F).univ m).X
      (LefschetzOneOne.StageTwo.analytifiedPicardClass ((F).univ m).X
        (G34PaperHmwcContinuity.graphCubicLine m)) = q • ((F).univ m).pol := by
  refine ⟨3, by norm_num, ?_⟩
  rw [← LefschetzOneOne.StageTwo.framePicardMap_analytification ((F).univ m).X
    (G34PaperHmwcContinuity.graphCubicLine m)
    (LefschetzOneOne.StageTwo.AnalyticPullback.analytifiedLine ((F).univ m).X
      (G34PaperHmwcContinuity.graphCubicLine m)) ⟨Iso.refl _⟩]
  apply spec_bh4_periodPair_ext
  intro a b
  obtain ⟨l, rfl⟩ := (weilPeriodIntegralMarking 3 1 (by norm_num) (F).univ
    boundary_g34_universalFamily_fibres m).surjective a
  obtain ⟨v, rfl⟩ := (weilPeriodIntegralMarking 3 1 (by norm_num) (F).univ
    boundary_g34_universalFamily_fibres m).surjective b
  rw [map_smul, smul_eq_mul, periodPair_pol_of_model (F).univ boundary_g34_universalFamily_fibres,
    periodPair_eq_graphChernPairing]
  exact G34PaperHmwcContinuityCubicChernPairingProofs.graphCubicLine_chernPairing m l v

/-- When `e` carries the polarisation of `X` to the cubic chart line, the class of the polarisation
of `X` is the pull-back by `e` of a nonzero rational multiple of the universal class
`((F).univ m).pol` (from the naturality step
`WeilAnalyticGeneratorClassSteps.polarisationClass_eq_homPullback_of_iso` and the value step
`graphCubicLineClass_eq_smul_pol_aux`). -/
theorem polarisationClass_of_framedCubicAt_aux {n : ℕ} (m : B)
    (X : FramedPolarisedAbelianScheme 8 g34N n ℂ) (e : Over.mk X.f ≅ ((F).univ m).X)
    (hcubic : FramedCubicAt m X e) :
    ∃ q : ℚ, q ≠ 0 ∧ polarisationClass X.toPolarisedAbelianScheme =
      homPullback e.hom 2 (q • ((F).univ m).pol) := by
  obtain ⟨q, hq, hcls⟩ := graphCubicLineClass_eq_smul_pol_aux m
  refine ⟨q, hq, ?_⟩
  rw [← hcls]
  exact HodgeLean.Foundations.Library.Families.WeilAnalyticGeneratorClassSteps.polarisationClass_eq_homPullback_of_iso
    X.toPolarisedAbelianScheme e (G34PaperHmwcContinuity.graphCubicLine m) hcubic

/-- Rosati skewness survives scaling the 2-vector and transport along a linear map `φ` with a left
inverse `ψ`: `φ ∘ J ∘ ψ` is skew for `q • ⋀² φ ω` when `J` is skew for `ω`.
Source: Birkenhake–Lange, *Complex Abelian Varieties*, 2nd ed. (2004), §5.1 (Rosati involution;
citation not checked against the text); `cp_contract_map`. -/
private theorem isRosatiSkew_smul_map_conj {V W : Type*} [AddCommGroup V] [Module ℚ V]
    [AddCommGroup W] [Module ℚ W] (φ : V →ₗ[ℚ] W) (ψ : W →ₗ[ℚ] V) (hψφ : ∀ v, ψ (φ v) = v)
    (q : ℚ) {ω : ⋀[ℚ]^2 V} {J : V →ₗ[ℚ] V} (h : Symplectic.IsRosatiSkew ω J) :
    Symplectic.IsRosatiSkew (q • exteriorPower.map 2 φ ω) (φ ∘ₗ J ∘ₗ ψ) := by
  have hdual (χ : Module.Dual ℚ W) :
      φ.dualMap ((φ ∘ₗ J ∘ₗ ψ).dualMap χ) = J.dualMap (φ.dualMap χ) :=
    LinearMap.ext fun v ↦ by simp only [LinearMap.dualMap_apply, LinearMap.comp_apply, hψφ]
  unfold Symplectic.IsRosatiSkew at h ⊢
  rw [map_smul, cp_contract_map]
  refine LinearMap.ext fun χ ↦ ?_
  have hχ := LinearMap.congr_fun h (φ.dualMap χ)
  simp only [LinearMap.comp_apply, LinearMap.neg_apply] at hχ
  simp only [LinearMap.comp_apply, LinearMap.neg_apply, LinearMap.smul_apply, hdual, hχ,
    map_neg, map_smul, hψφ, smul_neg]

/-- The conjugate by `e` of an endomorphism of the universal fibre acting on
degree-one cohomology by `W.J` is skew for the class of the polarisation of `X`, when that class is
the pull-back by `e` of a rational multiple of the universal class `((F).univ m).pol`. -/
theorem transportedGenerator_classRosatiSkew_aux {n : ℕ} (m : B)
    (X : FramedPolarisedAbelianScheme 8 g34N n ℂ) (e : Over.mk X.f ≅ ((F).univ m).X)
    (hclass : ∃ q : ℚ, polarisationClass X.toPolarisedAbelianScheme =
      homPullback e.hom 2 (q • ((F).univ m).pol))
    (u : AbelianEnd ((F).univ m).X)
    (hu : CupProductOfNatural.sheafPullbackLinear (TopCat.ofHom (Point.continuousMap u.hom)) 1 =
      ((F).univ m).W.J) :
    ClassRosatiSkew X.toPolarisedAbelianScheme (e.hom ≫ u.hom ≫ e.inv) := by
  obtain ⟨q, hq⟩ := hclass
  haveI := Library.Families.FLTComplexAdapters.isIntegral_left X.toPolarisedAbelianScheme
  haveI := Library.Families.FLTComplexAdapters.isProjective_hom X.toPolarisedAbelianScheme
  letI := X.L.grpObjOverMk
  have hU : homPullback u.hom 1 = ((F).univ m).W.J := LinearMap.ext fun x ↦
    (Motives.homPullback_eq_sheafPullback u.hom 1 x).trans
      ((CupProductOfNatural.sheafPullbackLinear_apply _ 1 x).symm.trans
        (congrArg (fun g ↦ g x) hu))
  have hid1 : ∀ y, homPullback e.inv 1 (homPullback e.hom 1 y) = y := fun y ↦ by
    rw [← LinearMap.comp_apply, ← spec_homPullback_comp, e.inv_hom_id, spec_homPullback_id,
      LinearMap.id_apply]
  have hc : homPullback (e.hom ≫ u.hom ≫ e.inv) 1 =
      homPullback e.hom 1 ∘ₗ ((F).univ m).W.J ∘ₗ homPullback e.inv 1 := by
    rw [spec_homPullback_comp, spec_homPullback_comp, hU]
  have hvec : polarizationVec (torusCohomology_cupProductOf (Over.mk X.f))
      (polarisationClass X.toPolarisedAbelianScheme) =
      q • exteriorPower.map 2 (homPullback e.hom 1)
        (polarizationVec (torusCohomology_cupProductOf ((F).univ m).X) ((F).univ m).pol) := by
    rw [hq, map_smul, spec_homPullback_eq_cupWedgeEquiv e.hom 2]
    simp only [polarizationVec, LinearMap.comp_apply, LinearEquiv.coe_coe, map_smul,
      LinearEquiv.symm_apply_apply]
  have hR := ((F).member m).polarized.rosati
  show Symplectic.IsRosatiSkew (polarizationVec (torusCohomology_cupProductOf (Over.mk X.f))
    (polarisationClass X.toPolarisedAbelianScheme)) (homPullback (e.hom ≫ u.hom ≫ e.inv) 1)
  rw [hvec, hc]
  exact isRosatiSkew_smul_map_conj _ _ hid1 q hR

/-- The fibres of `X` have dimension `8`, and every Lie action of the conjugate by a
pointed `e` of an endomorphism of the universal fibre acting on degree-one cohomology by `W.J` has
trace `0`. -/
theorem transportedGenerator_lieTrace_aux {n : ℕ} (m : B)
    (X : FramedPolarisedAbelianScheme 8 g34N n ℂ) (e : Over.mk X.f ≅ ((F).univ m).X)
    (hzero : FramedZeroAt m X e) (u : AbelianEnd ((F).univ m).X)
    (hu : CupProductOfNatural.sheafPullbackLinear (TopCat.ofHom (Point.continuousMap u.hom)) 1 =
      ((F).univ m).W.J) :
    dim (Over.mk X.f).left = 2 * 4 ∧
      ∀ A : (Fin (dim (Over.mk X.f).left) → ℂ) →ₗ[ℂ] (Fin (dim (Over.mk X.f).left) → ℂ),
        (letI := X.L.grpObjOverMk
          ∀ v, Point.map (e.hom ≫ u.hom ≫ e.inv)
              (complexExponential (Over.mk X.f) (dim (Over.mk X.f).left) v).toMul =
            (complexExponential (Over.mk X.f) (dim (Over.mk X.f).left) (A v)).toMul) →
        LinearMap.trace ℂ (Fin (dim (Over.mk X.f).left) → ℂ) A = 0 := by
  -- The dimension: `e.hom.left` is a homeomorphism and `2 · dim X_m = 16`.
  haveI : IsIso e.hom.left := inferInstanceAs (IsIso ((Over.forget _).map e.hom))
  have hdim : dim (Over.mk X.f).left = 2 * 4 := by
    have h2 := G34HModFamilyIso.two_mul_dim_eq m
    unfold TopologicalSpace.dim at h2 ⊢
    rw [IsHomeomorph.topologicalKrullDim_eq _ e.hom.left.homeomorph.isHomeomorph]
    omega
  refine ⟨hdim, fun A hA ↦ ?_⟩
  haveI := Library.Families.FLTComplexAdapters.isIntegral_left X.toPolarisedAbelianScheme
  haveI := Library.Families.FLTComplexAdapters.isProjective_hom X.toPolarisedAbelianScheme
  letI : GrpObj (Over.mk X.f) := X.L.grpObjOverMk
  haveI : IsCommMonObj (Over.mk X.f) := X.L.isCommMonObj_grpObjOverMk X.comm
  -- `e` is pointed (`hzero` and the theta value at the origin), so `e.hom` and `e.inv` are
  -- homomorphisms with analytic representations `Le` and `Li`.
  have hone : Point.map e.hom (1 : ComplexPoint (Over.mk X.f)) = 1 := by
    apply Over.OverMorphism.ext
    have h1 := congrArg Subtype.val (X.L.overHomToSchemeHomOver_one (𝟙 (Spec (CommRingCat.of ℂ))))
    change (1 : ComplexPoint (Over.mk X.f)).left = (X.L.one (𝟙 (Spec (CommRingCat.of ℂ)))).1 at h1
    change (1 : ComplexPoint (Over.mk X.f)).left ≫ e.hom.left = _
    rw [h1]
    refine hzero.trans (congrArg Over.Hom.left ?_)
    have h : G34PaperHmwcContinuity.graphPeriodPoint m 0 0 = (1 : ComplexPoint ((F).univ m).X) := by
      rw [G34PaperHmwcContinuity.graphPeriodPoint_eq_abelianLatticeLoop]
      change Additive.toMul (oneParameterSubgroup ((F).univ m).X
        (TopologicalSpace.dim ((F).univ m).X.left) _ 0) = Additive.toMul 0
      exact congrArg Additive.toMul (map_zero _)
    simpa only [G34PaperHmwcContinuity.graphPeriodPoint, Complex.ofReal_zero, zero_smul] using h
  haveI : IsMonHom e.hom := G34PaperModuliU4cPointed.isMonHom_of_pointed e.hom hone
  have honeInv : Point.map e.inv (1 : ComplexPoint ((F).univ m).X) = 1 := by
    rw [← hone, ← Point.map_comp_apply, e.hom_inv_id, Point.map_id]
  haveI : IsMonHom e.inv := G34PaperModuliU4cPointed.isMonHom_of_pointed e.inv honeInv
  obtain ⟨Le, hLe⟩ := spec_abelianHom_analyticRepresentation e.hom
  obtain ⟨Li, hLi⟩ := spec_abelianHom_analyticRepresentation e.inv
  -- The root generator of the universal fibre (J4) acts by `W.J` with a trace-zero Lie action.
  obtain ⟨-, hlev⟩ := G34RetainedCubic.jointGraphLevel_isBasis (le_refl 3) m
  obtain ⟨a, Au, -, ha, -, -, hexp, htr⟩ := G34RetainedCubic.jointGraph_exists_nativeGenerator m hlev
    (G34RetainedCubic.jointGraphCubic_properties m)
  have hgrp : (@relativeGroupLawOfGrpObj ℂ _ _ ((F).univ m).X.hom ((F).univ m).grp).grpObjOverMk =
      ((F).univ m).grp := by
    letI : GrpObj (Over.mk ((F).univ m).X.hom) := ((F).univ m).grp
    let L := relativeGroupLawOfGrpObj ℂ ((F).univ m).X.hom
    apply GrpObj.ext
    apply MonObj.ext
    let Y := Over.mk ((F).univ m).X.hom
    apply (overHomEquivSchemeHomOver (MonoidalCategoryStruct.tensorObj Y Y)
      ((F).univ m).X.hom).injective
    rw [L.grpObjOverMk_mul_eq, relativeGroupLawOfGrpObj_mul]
    change overHomToSchemeHomOver (CartesianMonoidalCategory.fst Y Y *
      CartesianMonoidalCategory.snd Y Y) = _
    exact congrArg overHomToSchemeHomOver (MonObj.mul_eq_mul Y).symm
  have hexp' : letI : GrpObj ((F).univ m).X :=
        (@relativeGroupLawOfGrpObj ℂ _ _ ((F).univ m).X.hom ((F).univ m).grp).grpObjOverMk
      ∀ w, Point.map a (complexExponential ((F).univ m).X (dim ((F).univ m).X.left) w).toMul =
        (complexExponential ((F).univ m).X (dim ((F).univ m).X.left) (Au w)).toMul := hexp
  rw [hgrp] at hexp'
  have hexpP : ∀ w, Point.map a (complexExponential ((F).univ m).X (dim ((F).univ m).X.left) w).toMul =
      (complexExponential ((F).univ m).X (dim ((F).univ m).X.left) (Au w)).toMul := hexp'
  -- `u.hom = a`: both are pointed and act by `W.J` on degree-one cohomology.
  have hpull (f : ((F).univ m).X ⟶ ((F).univ m).X)
      (hf : CupProductOfNatural.sheafPullbackLinear (TopCat.ofHom (Point.continuousMap f)) 1 =
        ((F).univ m).W.J) : homPullback f 1 = ((F).univ m).W.J := LinearMap.ext fun x ↦
    (Motives.homPullback_eq_sheafPullback f 1 x).trans
      ((CupProductOfNatural.sheafPullbackLinear_apply _ 1 x).symm.trans
        (congrArg (fun g ↦ g x) hf))
  have ha1 : Point.map a (1 : ComplexPoint ((F).univ m).X) = 1 := by
    have h0 := hexpP 0
    rwa [map_zero, complexExponential_zero, toMul_zero] at h0
  have hu1 : Point.map u.hom (1 : ComplexPoint ((F).univ m).X) = 1 := by
    change (1 : Over.mk (𝟙 (Spec (CommRingCat.of ℂ))) ⟶ ((F).univ m).X) ≫ u.hom = 1
    exact MonObj.one_comp u.hom
  have hua : u.hom = a := G34PaperModuliU4cPointed.pointed_hom_ext_of_homPullback u.hom a hu1 ha1
    ((hpull _ hu).trans (hpull _ ha).symm)
  -- `Le ∘ Li = id`, and the Lie action of the conjugate is `Li ∘ Au ∘ Le`.
  have hLL : Le ∘ₗ Li = LinearMap.id := by
    apply spec_analyticRepresentation_unique ((F).univ m).X
    intro w
    apply Additive.toMul.injective
    rw [LinearMap.comp_apply, hLe, hLi, ← Point.map_comp_apply, e.inv_hom_id, Point.map_id,
      LinearMap.id_apply]
  have hAA : Li ∘ₗ Au ∘ₗ Le = A := by
    apply spec_analyticRepresentation_unique (Over.mk X.f)
    intro v
    apply Additive.toMul.injective
    rw [LinearMap.comp_apply, LinearMap.comp_apply, hLi, ← hexpP, hLe, ← hua]
    exact hA v
  rw [← hAA, LinearMap.trace_comp_comm', LinearMap.comp_assoc, hLL, LinearMap.comp_id]
  exact htr

end HodgeLean.Foundations.Program.G34Native.G34PaperHmwcFramedClassStepsProofs
