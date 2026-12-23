module

public import HodgeLean.Foundations.Program.G34Native.Assembly.G34NativeJointDefs
import HodgeLean.Foundations.AbelianQuotient.IntegralInverse
import HodgeLean.Foundations.Library.Abelian.ModelHomPullback
import HodgeLean.Foundations.Library.BaseChange.CechSchemeIsoTransport
import HodgeLean.Foundations.Library.BaseChange.GeometricSectionMap
import HodgeLean.Foundations.Library.Families.ComplexRosatiCocycleSteps
import HodgeLean.Foundations.Library.Families.ComplexRosatiCocycleTools
import HodgeLean.Foundations.Library.Families.FLTComplexAdapters
import HodgeLean.Foundations.Library.Families.PolarisedAbelianSchemeOfGrpObjLevel
import HodgeLean.Foundations.Library.Families.ThetaAmpleDegreeOneCoordinates
import all HodgeLean.Foundations.Library.Families.ThetaAmpleSections
import HodgeLean.Foundations.Library.Families.ThetaReferencePresentation
import HodgeLean.Foundations.Library.Families.WeilAnalyticGeneratorFieldInputsProofs
import HodgeLean.Foundations.Library.Families.WeilOrderInstallation
import HodgeLean.Foundations.Program.G34Native.Assembly.G34CTrimInterface
import HodgeLean.Foundations.Program.G34Native.Assembly.G34GraphMarkedThetaModel
import all HodgeLean.Foundations.Program.G34Native.Assembly.G34GraphMarkedThetaModelStepsProofs
import HodgeLean.Foundations.Program.G34Native.Assembly.G34GraphReferenceThetaPresentation
import HodgeLean.Foundations.Program.G34Native.Assembly.G34RetainedCubicMarkedComparison
import HodgeLean.Foundations.Program.G34Native.BoundaryPeriodGraphQuotient
import HodgeLean.Foundations.Program.G34Native.BoundaryPeriodPolarizationProofs
import all HodgeLean.Foundations.Program.G34Native.BoundaryPeriodTorusDefs
import HodgeLean.Foundations.Program.G34Native.G34O1Theta
import HodgeLean.Foundations.Program.SchoenCycleS3LinearPoints
import HodgeLean.Foundations.Program.SchoenPolynomialProjectivePermutations
import HodgeLean.Foundations.Program.SchoenSelectedGeometryThetaExponential
import HodgeLean.Foundations.Program.TorusAlgebraizationB56Evaluate
import HodgeLean.Foundations.Program.TorusTorsionProofs
import HodgeLean.Ported.FLT.Theorems.Thm_AlgebraicGeometry_FramedPolarisedAbelianScheme_reframe_perm
import HodgeLean.Ported.FLT.Theorems.Thm_AlgebraicGeometry_Scheme_Modules_IsInvertible_dual_monoidalV2
import HodgeLean.Ported.NYLL.SchemeTheory.Modules.ProjectivePresentation.ProjectivePresentationCharts
meta import Batteries.Tactic.OpenPrivate

/-! # pointwise Joint proof targets -/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits NeronModelInfra GoodReductionJacobian
open HodgeLean.Papers HodgeLean.Foundations
open HodgeLean.Foundations.Library.Analytic
open HodgeLean.Foundations.Library.Families.PolarisedAbelianSchemeOfGrpObj
open HodgeLean.Foundations.Library.Families.WeilAnalyticGenerator
open HodgeLean.Foundations.Program.G34Native.BoundaryPeriodTorus
open scoped ContDiff Manifold

namespace HodgeLean.Foundations.Program.G34Native.G34RetainedCubic

open G34PaperHmwc G34PaperModuliA2W

local notation "X[" m "]" => g32t_Sixfold.X (wtr_UniversalFamily.univ boundary_g34_universalFamily m)
local notation "CSpec" => Spec (CommRingCat.of ℂ)
local notation "Cover" => ((Fin 4 ⊕ Fin 4) → ℂ)

namespace G34NativeJointProofs

section LevelAndCubic

open HodgeLean.Foundations.Library.Families
open scoped CategoryTheory.MonObj

private theorem graphTheta_group (m : wtr_Domain 4) :
    letI : GrpObj X[m] := (boundary_g34_universalFamily.univ m).grp
    theta m 0 = 1 ∧ ∀ x y, theta m (x + y) = theta m x * theta m y := by
  let thetaFor (fibres : wtr_Domain 4 → wtr_Variety 4)
      (h : fibres = weil_period_fibre 3 1 (by norm_num)) :
      b2_fiberTorus (B := wtr_Domain 4) latticeSystem filtration m ≃ₜ ComplexPoint (fibres m).X := by
    rw [h]
    exact b5_thetaEquiv _ (filtration m) (graphPolarization_weightOne m)
      (weil_period_E (weil_period_diag 3 1)) (graphPolarization_riemann m)
  have step (fibres : wtr_Domain 4 → wtr_Variety 4)
      (h : fibres = weil_period_fibre 3 1 (by norm_num)) :
      letI : GrpObj (fibres m).X := (fibres m).grp
      thetaFor fibres h 0 = 1 ∧ ∀ x y, thetaFor fibres h (x + y) =
        thetaFor fibres h x * thetaFor fibres h y := by
    subst fibres
    have hg := b5_group_aux _ (filtration m) (graphPolarization_weightOne m)
      (weil_period_E (weil_period_diag 3 1)) (graphPolarization_riemann m)
    exact ⟨hg.1, hg.2.1⟩
  exact step _ boundary_g34_universalFamily_fibres

private theorem graphSection_nsmul {Y : Scheme} {f : Y ⟶ CSpec} [GrpObj (Over.mk f)]
    (p : ComplexPoint (Over.mk f)) (n : ℕ) :
    (relativeGroupLawOfGrpObj ℂ f).nsmul (𝟙 CSpec) n (overHomToSchemeHomOver p) =
      overHomToSchemeHomOver (p ^ n) := by
  induction n with
  | zero => rw [pow_zero]; rfl
  | succ n ih =>
    rw [RelativeGroupLaw.nsmul_succ, ih, pow_succ]
    simp only [relativeGroupLawOfGrpObj, schemeHomOverToOverHom_overHomToSchemeHomOver]

private theorem graphLevel_sum_basis {I : Type} [Fintype I] (e : Fin 16 ≃ I) {n : ℕ}
    (c : Fin 16 → Fin n) :
    (∑ i, (c i : ℕ) • Pi.basisFun ℤ I (e i)) = fun j ↦ ((c (e.symm j)).val : ℤ) := by
  classical
  funext j
  simp only [Finset.sum_apply, Pi.smul_apply, Pi.basisFun_apply]
  rw [Finset.sum_eq_single (e.symm j)]
  · simp only [Equiv.apply_symm_apply, Pi.single_eq_same, nsmul_eq_mul, mul_one]
  · intro i _ hi
    have hne : e i ≠ j := fun h ↦ hi (e.injective (h.trans (e.apply_symm_apply j).symm))
    rw [Pi.single_eq_of_ne hne.symm, smul_zero]
  · exact fun h ↦ (h (Finset.mem_univ _)).elim

theorem jointGraphLevel_isBasis_aux
    {n : ℕ} (hn : 3 ≤ n) (m : wtr_Domain 4) :
    let L := relativeGroupLawOfGrpObj ℂ X[m].hom
    (L.one (𝟙 CSpec)).1 = (jointGraphPoint m 0).left ∧
    IsLevelBasis L 8 n (jointGraphLevel m n) := by
  classical
  let Λ := weil_period_Lattice (Fin 4 ⊕ Fin 4)
  let e : Fin 16 ≃ ((Fin 4 ⊕ Fin 4) × Fin 2) := Fintype.equivOfCardEq (by decide)
  let b (i : Fin 16) : Λ := Pi.basisFun ℤ ((Fin 4 ⊕ Fin 4) × Fin 2) (e i)
  let L := relativeGroupLawOfGrpObj ℂ X[m].hom
  letI : GrpObj X[m] := (boundary_g34_universalFamily.univ m).grp
  have hc : L.IsCommutative :=
    fun t x y ↦ relativeGroupLawOfGrpObj_mul_comm_of_isCommMonObj inferInstance t x y
  let latticeMap : Λ →+ (latticeSystem.cFiber m) ⧸ filtration m := b2_latticeMap Λ (filtration m)
  let scale : Λ →+ (latticeSystem.cFiber m) ⧸ filtration m :=
    AddMonoidHom.mk' (fun l ↦ (n : ℂ)⁻¹ • latticeMap l) (fun l l' ↦
      (congrArg ((n : ℂ)⁻¹ • ·) (latticeMap.map_add l l')).trans (smul_add _ _ _))
  let φ : Λ →+ b2_fiberTorus (B := wtr_Domain 4) latticeSystem filtration m :=
    (QuotientAddGroup.mk' latticeMap.range).comp scale
  have hker (l : Λ) : φ l = 0 ↔ l ∈ (nsmulAddMonoidHom n : Λ →+ Λ).range :=
    b5_torsion_halfLattice_eq_zero_iff Λ (filtration m) (graphPolarization_weightOne m) n
      (by omega) l
  have hmark (i : Fin 16) : jointGraphPoint m (retainedCubicMarkLift n m i.succ) =
      theta m (φ (b i)) := by
    let a := (n : ℂ)⁻¹
    let v := graphPeriodShift m (b i)
    have hq : (filtration m).mkQ (graphQuotientLift (a • v)) =
        a • b2_latticeMap Λ (filtration m) (b i) := calc
      _ = (filtration m).mkQ (a • graphQuotientLift v) :=
        congrArg (filtration m).mkQ (graphQuotientLift.map_smul a v)
      _ = a • (filtration m).mkQ (graphQuotientLift v) :=
        (filtration m).mkQ.map_smul a (graphQuotientLift v)
      _ = _ := congrArg (a • ·) (BoundaryPeriodPolarizationProofs.graphPeriodShift_mkQ m (b i))
    exact congrArg (fun q ↦ theta m (QuotientAddGroup.mk q)) hq
  obtain ⟨hzero, hadd⟩ := graphTheta_group m
  have hzeroLift : jointGraphPoint m 0 = theta m 0 := by
    have h : (filtration m).mkQ (graphQuotientLift 0) = 0 :=
      (congrArg (filtration m).mkQ graphQuotientLift.map_zero).trans (filtration m).mkQ.map_zero
    exact (congrArg (fun q ↦ theta m (QuotientAddGroup.mk q)) h).trans
      (congrArg (theta m) (QuotientAddGroup.mk_zero _))
  have hφn (l : Λ) : n • φ l = 0 := by
    rw [← map_nsmul]
    exact (hker (n • l)).2 ⟨l, rfl⟩
  have hpows (x : b2_fiberTorus (B := wtr_Domain 4) latticeSystem filtration m) (a : ℕ) :
      theta m (a • x) = theta m x ^ a := by
    induction a with
    | zero => rwa [zero_nsmul, pow_zero]
    | succ a ih =>
      calc
        theta m ((a + 1) • x) = theta m (a • x + x) := congrArg (theta m) (succ_nsmul _ _)
        _ = theta m (a • x) * theta m x := hadd _ _
        _ = theta m x ^ a * theta m x := congrArg (· * theta m x) ih
        _ = theta m x ^ (a + 1) := (pow_succ (theta m x) a).symm
  have ht (i : Fin 16) : L.nsmul (𝟙 CSpec) n (jointGraphLevel m n i) = L.one (𝟙 CSpec) := by
    change L.nsmul (𝟙 CSpec) n
      (overHomToSchemeHomOver (jointGraphPoint m (retainedCubicMarkLift n m i.succ))) = _
    rw [hmark, graphSection_nsmul, ← hpows, hφn, hzero]
    rfl
  have hgeom (k : Type) [Field k] [IsAlgClosed k] (sk : ℂ →+* k) :
      let t := Spec.map (CommRingCat.ofHom sk)
      let P := fun i ↦ GoodReductionJacobian.schemeHomOverComp t (Category.comp_id _)
        (jointGraphLevel m n i)
      (∀ c c' : Fin 16 → Fin n,
        L.finComb t P (fun i ↦ (c i : ℕ)) = L.finComb t P (fun i ↦ (c' i : ℕ)) → c = c') ∧
      (∀ Q : SchemeHomOver t X[m].hom, L.nsmul t n Q = L.one t →
        ∃ c : Fin 16 → Fin n, L.finComb t P (fun i ↦ (c i : ℕ)) = Q) := by
    letI : Algebra ℂ k := sk.toAlgebra
    let t := Spec.map (CommRingCat.ofHom (algebraMap ℂ k))
    let pull := fun p : SchemeHomOver (𝟙 CSpec) X[m].hom ↦
      GoodReductionJacobian.schemeHomOverComp t (Category.comp_id _) p
    let point (l : Λ) : SchemeHomOver (𝟙 CSpec) X[m].hom :=
      overHomToSchemeHomOver (theta m (φ l))
    let d : Λ →+ L.AlgPoints hc k := AddMonoidHom.mk' (fun l ↦ RelativeGroupLaw.AlgPoints.ofPoint
      (pull (point l))) (fun l l' ↦ by
        apply RelativeGroupLaw.AlgPoints.toPoint_injective
        change pull (point (l + l')) = L.mul t (pull (point l)) (pull (point l'))
        have h : point (l + l') = L.mul (𝟙 CSpec) (point l) (point l') := by
          change overHomToSchemeHomOver (theta m (φ (l + l'))) = _
          rw [map_add, hadd]
          simp only [point, L, relativeGroupLawOfGrpObj,
            schemeHomOverToOverHom_overHomToSchemeHomOver]
        rw [h]
        exact L.mul_natural _ _ t (Category.comp_id _) _ _)
    let lift (c : Fin 16 → Fin n) : Λ := fun j ↦ ((c (e.symm j)).val : ℤ)
    have hcomb (c : Fin 16 → Fin n) :
        L.finComb t (fun i ↦ pull (jointGraphLevel m n i)) (fun i ↦ (c i : ℕ)) =
          RelativeGroupLaw.AlgPoints.toPoint (d (lift c)) := by
      have hb (i : Fin 16) : pull (jointGraphLevel m n i) =
          RelativeGroupLaw.AlgPoints.toPoint (d (b i)) :=
        congrArg (fun p : ComplexPoint X[m] ↦ pull (overHomToSchemeHomOver p)) (hmark i)
      calc
        _ = L.finComb t (fun i ↦ RelativeGroupLaw.AlgPoints.toPoint (d (b i)))
            (fun i ↦ (c i : ℕ)) :=
          congrArg (fun P ↦ L.finComb t P (fun i ↦ (c i : ℕ))) (funext hb)
        _ = RelativeGroupLaw.AlgPoints.toPoint (∑ i, (c i : ℕ) • d (b i)) :=
          PolarisedAbelianSchemeOfGrpObjLevel.finComb_eq_toPoint_sum L hc
            (fun i ↦ d (b i)) (fun i ↦ (c i : ℕ))
        _ = RelativeGroupLaw.AlgPoints.toPoint (∑ i, d ((c i : ℕ) • b i)) :=
          congrArg RelativeGroupLaw.AlgPoints.toPoint
            (Finset.sum_congr rfl (fun i _ ↦ (map_nsmul d (c i : ℕ) (b i)).symm))
        _ = RelativeGroupLaw.AlgPoints.toPoint (d (∑ i, (c i : ℕ) • b i)) :=
          congrArg RelativeGroupLaw.AlgPoints.toPoint (map_sum d _ Finset.univ).symm
        _ = _ := congrArg (fun l ↦ RelativeGroupLaw.AlgPoints.toPoint (d l)) (graphLevel_sum_basis e c)
    have hbase (l l' : Λ) (h : d l = d l') : φ l = φ l' := by
      haveI : Epi t := PolarisedAbelianSchemeOfGrpObjLevel.epi_specMap_of_field sk
      apply (theta m).injective
      exact Over.OverMorphism.ext ((cancel_epi t).1
        (congrArg (fun x : L.AlgPoints hc k ↦ (RelativeGroupLaw.AlgPoints.toPoint x).1) h))
    have hinj : Function.Injective (fun c : Fin 16 → Fin n ↦ d (lift c)) := by
      intro c c' h
      have hz : φ (lift c - lift c') = 0 := calc
        _ = φ (lift c) - φ (lift c') := map_sub φ _ _
        _ = φ (lift c') - φ (lift c') := congrArg (· - φ (lift c')) (hbase (lift c) (lift c') h)
        _ = 0 := sub_self _
      obtain ⟨l, hl⟩ := (hker _).1 hz
      funext i
      apply Fin.ext
      have hcoord := congrFun hl (e i)
      change n • l (e i) = ((c (e.symm (e i))).val : ℤ) - ((c' (e.symm (e i))).val : ℤ) at hcoord
      rw [Equiv.symm_apply_apply, nsmul_eq_mul] at hcoord
      have h₁ := (c i).isLt
      have h₂ := (c' i).isLt
      have hmod : ((c' i).val : ℤ) ≡ ((c i).val : ℤ) [ZMOD (n : ℤ)] :=
        Int.modEq_iff_dvd.mpr ⟨l (e i), hcoord.symm⟩
      change ((c' i).val : ℤ) % (n : ℤ) = ((c i).val : ℤ) % (n : ℤ) at hmod
      rw [Int.emod_eq_of_lt (by omega) (by omega), Int.emod_eq_of_lt (by omega) (by omega)] at hmod
      omega
    constructor
    · intro c c' h
      exact hinj (RelativeGroupLaw.AlgPoints.toPoint_injective ((hcomb c).symm.trans (h.trans (hcomb c'))))
    · intro Q hQ
      let T := Submodule.torsionBy ℤ (L.AlgPoints hc k) (n : ℤ)
      have hmem (l : Λ) : d l ∈ T := by
        apply (Submodule.mem_torsionBy_iff _ _).2
        rw [natCast_zsmul]
        refine (map_nsmul d n l).symm.trans ?_
        have hnl : point (n • l) = L.one (𝟙 CSpec) := by
          change overHomToSchemeHomOver (theta m (φ (n • l))) = _
          rw [map_nsmul, hφn, hzero]
          rfl
        apply RelativeGroupLaw.AlgPoints.toPoint_injective
        change pull (point (n • l)) = L.one t
        rw [hnl]
        exact L.one_natural _ _ t (Category.comp_id _)
      let combination : (Fin 16 → Fin n) → T := fun c ↦ ⟨d (lift c), hmem (lift c)⟩
      have hcount : Nat.card T = n ^ 16 :=
        L.natCard_torsionBy_algPoints_eq_pow_of_topologicalKrullDim_eq hc
          (abelianSchemePropertyBundle_of_field X[m].hom) 8
          (topologicalKrullDim_preimage_eq X[m].hom (g34Fibre_topologicalKrullDim m)) k n
          (Nat.cast_ne_zero.mpr (by omega))
      haveI : Finite T := Nat.finite_of_card_ne_zero (by rw [hcount]; exact pow_ne_zero 16 (by omega))
      have hsurj : Function.Surjective combination := (Function.Injective.bijective_of_nat_card_le
        (f := combination) (fun a b h ↦ hinj (congrArg Subtype.val h)) (by
          rw [hcount, Nat.card_eq_fintype_card, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin])).2
      let q : L.AlgPoints hc k := RelativeGroupLaw.AlgPoints.ofPoint Q
      have hq : q ∈ T := (Submodule.mem_torsionBy_iff _ _).2
        ((RelativeGroupLaw.AlgPoints.natCast_zsmul_eq_zero_iff n q).2 hQ)
      obtain ⟨c, h⟩ := hsurj ⟨q, hq⟩
      exact ⟨c, (hcomb c).trans (congrArg (fun x : T ↦ RelativeGroupLaw.AlgPoints.toPoint x.val) h)⟩
  exact ⟨congrArg (fun p : ComplexPoint X[m] ↦ p.left) (hzeroLift.trans hzero).symm,
    ⟨ht, fun k _ _ sk ↦ (hgeom k sk).1, fun k _ _ sk ↦ (hgeom k sk).2⟩⟩

theorem jointGraphCubic_properties_aux
    (m : wtr_Domain 4) : JointGraphCubicProperties m := by
  classical
  let c := graphCubeFrameAt m
  let w : c.domain := ⟨m, c.center_mem⟩
  let X := X[m]
  let j := retainedCubicImmersion w
  let M := jointGraphCubicLine m
  have hM : M.IsInvertible := (ProjSpace.isInvertible_twistingSheaf ℂ c.n).pullback j
  have hbase : j ≫ ProjSpace.π ℂ c.n = X.hom := by
    change ((c.chart.2.2 w).choose ≫ (ProjSpace.projectiveSpaceIso ℂ c.n).hom) ≫
      ProjSpace.π ℂ c.n = X.hom
    rw [Category.assoc, ProjSpace.projectiveSpaceIso_hom_π]
    exact (c.chart.2.2 w).choose_spec.2.1
  haveI : IsClosedImmersion (c.chart.2.2 w).choose := (c.chart.2.2 w).choose_spec.1
  have hj : IsClosedImmersion j :=
    IsClosedImmersion.comp (c.chart.2.2 w).choose (ProjSpace.projectiveSpaceIso ℂ c.n).hom
  have hp :=
    HodgeLean.Ported.FLT.AlgebraicGeometry.Scheme.Modules.ProjPresentation.exists_projPresentation_pullback_sigma_eq_toProj_eq
      j (ProjSpace.twistingSheafPresentation ℂ c.n)
  obtain ⟨P₀, _, hP₀⟩ := hp
  have hP₀' : P₀.toProj = j := hP₀.trans (Category.comp_id _)
  let P : M.ProjPresentation X.hom c.n :=
    ⟨P₀.σ, P₀.toProj, P₀.toProj_π.trans hbase, P₀.frame, P₀.app_ratio_smul⟩
  refine ⟨hM, ⟨c.n, P, hP₀'.symm ▸ hj⟩, ?_⟩
  letI : IsIntegral X.left := (boundary_g34_universalFamily.univ m).integral
  letI : Smooth X.hom := (boundary_g34_universalFamily.univ m).smooth
  letI : IsProjective X.hom := (boundary_g34_universalFamily.univ m).projective
  obtain ⟨u, _, _, Q, hQ, δ, b, _, _, _, _, _, hcover, _, hmap⟩ :=
    G34GraphMarkedThetaModel.exists_graphMarkedThetaModel m
  obtain ⟨C⟩ := ThetaAmpleComparison.referenceFactorCoordinates_of_thetaPresentation
    X u Q hQ 0 δ b P hcover (hP₀'.trans hmap)
  let T := ThetaAmpleComparison.sectionMapOfFactor (X := X) u Q 3 0 C.coordinates
  have hTinj : Function.Injective T :=
    (ThetaAmpleComparison.globalFactorEquiv u Q 3 0).injective.comp
      ((C.coordinates.sections ⊤).injective.comp
        (HodgeLean.Foundations.LefschetzOneOne.analytifyGlobalSection_line_injective X
          (ThetaAmpleComparison.lineOfInvertible hM)))
  have hTb (i : Fin (c.n + 1)) : T (P.σ i) = b i := by
    apply Subtype.ext
    funext z
    exact C.basis_value i z
  -- The pulled-back coordinate sections supply a preimage for every theta basis element.
  have hTsurj : Function.Surjective T := by
    apply LinearMap.range_eq_top.mp
    apply top_unique
    rw [← b.span_eq]
    apply Submodule.span_le.mpr
    rintro _ ⟨i, rfl⟩
    exact ⟨P.σ i, hTb i⟩
  have hrank : Module.finrank ℂ (Scheme.Modules.sectionModuleOverBase X.hom M ⊤) = g34N + 1 :=
    (LinearEquiv.ofBijective T ⟨hTinj, hTsurj⟩).finrank_eq.trans
      ((Module.finrank_eq_card_basis b).trans (by rw [Fintype.card_fin, g34_graphCubeFrameAt_rank m]))
  intro k _ _ sk
  calc
    Scheme.Modules.geomFibreH0Finrank X.hom M k sk =
        Scheme.Modules.geomFibreH0Finrank X.hom M ℂ (RingHom.id ℂ) := by
      simpa only [RingHom.comp_id] using
        Scheme.Modules.geomFibreH0Finrank_comp_eq X.hom M hM ℂ k (RingHom.id ℂ) sk
    _ = g34N + 1 :=
      (Scheme.Modules.geomFibreH0Finrank_id_eq_finrank_sections ℂ X.hom M hM).trans hrank

end LevelAndCubic

section

open Scheme.Modules HodgeLean.Foundations.LefschetzOneOne
open HodgeLean.Foundations.Library.Families.ThetaAmpleComparison
open scoped BigOperators TensorProduct
open private sectionMapOfFactor from HodgeLean.Foundations.Library.Families.ThetaAmpleSections

private def pullbackSectionsOverComplex {Y Z : Scheme} (f : Y ⟶ CSpec) (g : Z ⟶ CSpec)
    (p : Z ⟶ Y) (hp : p ≫ f = g) (M : Y.Modules) :
    sectionModuleOverBase f M ⊤ →ₗ[ℂ]
      sectionModuleOverBase g ((Scheme.Modules.pullback p).obj M) (p ⁻¹ᵁ ⊤) := by
  have hs : Scheme.TwoAffineOpenCover.specMap ℂ ℂ = 𝟙 CSpec := Spec.map_id _
  exact pullbackSectionLinear f g p (by rw [hs, Category.comp_id, hp]) M ⊤

private def identityFibreSectionEquiv {Y : Scheme} (f : Y ⟶ CSpec) (M : Y.Modules) :
    sectionModuleOverBase f M ⊤ ≃ₗ[ℂ]
      sectionModuleOverBase (pullback.snd f (𝟙 CSpec))
        ((Scheme.Modules.pullback (pullback.fst f (𝟙 CSpec))).obj M) ⊤ := by
  let p := pullback.fst f (𝟙 CSpec)
  haveI : IsIso p := inferInstanceAs (IsIso (pullback.fst f (𝟙 CSpec)))
  haveI : IsIso ((pullbackPushforwardAdjunction p).unit.app M) :=
    CechSchemeIsoTransport.isIso_pullbackUnit_of_iso (asIso p) M
  apply LinearEquiv.ofBijective
    (pullbackSectionsOverComplex f (pullback.snd f (𝟙 CSpec)) p
      ((pullback.condition (f := f) (g := 𝟙 CSpec)).trans (Category.comp_id _)) M)
  exact ConcreteCategory.bijective_of_isIso (((pullbackPushforwardAdjunction p).unit.app M).app ⊤)

private theorem identityFibre_basis_iff {Y : Scheme} (f : Y ⟶ CSpec) (M : Y.Modules)
    {k : ℕ} {ι : Type} [Fintype ι] (e : Fin k ≃ ι) (σ : Fin k → Γ(M, ⊤)) :
    let p := pullback.fst f (𝟙 CSpec)
    let σ' (i : ι) : Γ((Scheme.Modules.pullback p).obj M, ⊤) := pullbackLocalSection p (σ (e.symm i))
    IsSectionBasis f M σ ↔ Function.Bijective (fun c : ι → ℂ ↦
      ∑ i, Polarisation.baseScalar f (𝟙 CSpec) (c i) • σ' i) := by
  classical
  intro p σ'
  let E := identityFibreSectionEquiv f M
  let v (i : Fin k) : sectionModuleOverBase f M ⊤ := σ i
  let reindex := Equiv.arrowCongr e.symm (Equiv.refl ℂ)
  have hsum (c : ι → ℂ) :
      E (Fintype.linearCombination ℂ v (reindex c)) =
        ∑ i, Polarisation.baseScalar f (𝟙 CSpec) (c i) • σ' i := by
    change E (∑ i, c (e i) • v i) = _
    rw [map_sum]
    refine Fintype.sum_equiv e _ _ fun i ↦ ?_
    refine (E.map_smul (c (e i)) (v i)).trans ?_
    let g := pullback.snd f (𝟙 CSpec)
    have hbase : g.appLE ⊤ ⊤ le_top = g.appTop := g.appLE_eq_app (U := ⊤)
    let pulled (i : Fin k) : Γ((Scheme.Modules.pullback p).obj M, ⊤) := pullbackLocalSection p (σ i)
    change (pullback.snd f (𝟙 CSpec)).appLE ⊤ ⊤ le_top
        ((Scheme.ΓSpecIso _).inv.hom (c (e i))) • pulled i = _
    exact congrArg₂ (fun (a : Γ(Limits.pullback f (𝟙 CSpec), ⊤))
      (s : Γ((Scheme.Modules.pullback p).obj M, ⊤)) ↦ a • s)
      (ConcreteCategory.congr_hom hbase _) (congrArg pulled (e.symm_apply_apply i).symm)
  change Function.Bijective (Fintype.linearCombination ℂ v) ↔ _
  simp only [← hsum]
  change _ ↔ Function.Bijective (E.toEquiv ∘ (Fintype.linearCombination ℂ v ∘ reindex))
  rw [Equiv.comp_bijective, Equiv.bijective_comp]

private theorem retainedPresentation_isSectionBasis
    {b : wtr_Domain 4} {n : ℕ} (w : (graphCubeFrameAt b).domain)
    (A : PolarisedAbelianScheme 8 (g34N + 1) n ℂ) (δ : Over.mk A.f ≅ X[w.val])
    (P : A.pol.ProjPresentation A.f (graphCubeFrameAt b).n)
    (hP : P.toProj = δ.hom.left ≫ retainedCubicImmersion w) :
    IsSectionBasis A.f A.pol P.σ := by
  classical
  let V := sectionModuleOverBase A.f A.pol ⊤
  let v (i : Fin ((graphCubeFrameAt b).n + 1)) : V := P.σ i
  obtain ⟨u, Q, C, lift, _, hvalues⟩ := G34O1Theta.g34RetainedSections_analytify_eq_graphBasis w A δ P hP
  let E := (sectionMapOfFactor u Q 3 0 C).comp
    (pullbackSectionsOverComplex A.f X[w.val].hom δ.inv.left (Over.w δ.inv) A.pol)
  have hind : LinearIndependent ℂ v := by
    refine Fintype.linearIndependent_iff.mpr fun a ha ↦ ?_
    have h := congrArg (fun s : V ↦ E s) ha
    rw [map_sum, map_zero] at h
    simp only [LinearMap.map_smul] at h
    have hgraph : ∑ i, a i • (graphCubeFrameAt b).basis w i = 0 := by
      apply Subtype.ext
      funext t
      let coord := b2_coord ((ℂ ⊗[ℤ] weil_period_Lattice (Fin 4 ⊕ Fin 4)) ⧸ filtration w.val)
      obtain ⟨x, hx⟩ := (filtration w.val).mkQ_surjective (coord.symm t)
      let z := graphQuotientCoordinates w.val x
      have hr : (filtration w.val).mkQ x = (filtration w.val).mkQ (graphQuotientLift z) :=
        (Submodule.Quotient.eq (filtration w.val)).mpr (graphQuotientCoordinates_remainder_mem w.val x)
      have ht : graphThetaCoordinates w.val z = t :=
        (congrArg coord (hr.symm.trans hx)).trans (coord.apply_symm_apply t)
      have he := congrArg
        (fun s : b5_sections (Fin u.rank → ℤ) u.filtration u.weightOne Q 3 ↦ s.val (lift z)) h
      simp only [Submodule.coe_sum, Submodule.coe_smul, Submodule.coe_zero, Finset.sum_apply,
        Pi.smul_apply, Pi.zero_apply] at he ⊢
      rw [← ht]
      refine (Finset.sum_congr rfl fun i _ ↦ ?_).trans he
      exact congrArg (a i • ·) (hvalues i z).symm
    exact Fintype.linearIndependent_iff.mp ((graphCubeFrameAt b).basis w).linearIndependent a hgraph
  have hrank : Module.finrank ℂ V = g34N + 1 := by
    have hid : Spec.map (CommRingCat.ofHom (RingHom.id ℂ)) = 𝟙 CSpec := Spec.map_id _
    let rank (t : CSpec ⟶ CSpec) := Module.finrank ℂ
      (sectionModuleOverBase (pullback.snd A.f t) ((Scheme.Modules.pullback (pullback.fst A.f t)).obj A.pol) ⊤)
    have h : rank (Spec.map (CommRingCat.ofHom (RingHom.id ℂ))) = g34N + 1 :=
      A.pol_finrank ℂ (RingHom.id ℂ)
    rw [hid] at h
    exact (identityFibreSectionEquiv A.f A.pol).finrank_eq.trans h
  haveI : FiniteDimensional ℂ V := FiniteDimensional.of_finrank_pos (hrank.symm ▸ Nat.succ_pos g34N)
  have hr : Module.finrank ℂ (Fin ((graphCubeFrameAt b).n + 1) → ℂ) = Module.finrank ℂ V := by
    rw [Module.finrank_fintype_fun_eq_card, Fintype.card_fin, g34_graphCubeFrameAt_rank, hrank]
  change Function.Bijective (Fintype.linearCombination ℂ v)
  have hinj := linearIndependent_iff_injective_fintypeLinearCombination.mp hind
  exact ⟨hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hr).mp hinj⟩

end

theorem jointGraphSchrodingerFrame_of_retainedPresentation_aux
    {b : wtr_Domain 4} {n : ℕ} (w : (graphCubeFrameAt b).domain)
    (e : Fin ((graphCubeFrameAt b).n + 1) ≃ (Fin 8 → ZMod 3))
    (hTheta : GraphCubeThetaPresentation (graphCubeFrameAt b).values (graphCubeFrameAt b).basis e)
    (A : PolarisedAbelianScheme 8 (g34N + 1) n ℂ) (δ : Over.mk A.f ≅ X[w.val])
    (P : A.pol.ProjPresentation A.f (graphCubeFrameAt b).n)
    (hP : P.toProj = δ.hom.left ≫ retainedCubicImmersion w) :
    let t := 𝟙 CSpec
    ∃ F : Polarisation.SchrodingerFrame A.f A.L A.pol t g34Delta,
      ∀ i, F.σ (e i) =
        (Scheme.Modules.pullbackLocalSection (pullback.fst A.f t) (P.σ i) :
          Γ((Scheme.Modules.pullback (pullback.fst A.f t)).obj A.pol,
            (pullback.fst A.f t) ⁻¹ᵁ ⊤)) := by
  classical
  let t := 𝟙 CSpec
  let σ (i : Fin ((graphCubeFrameAt b).n + 1)) :
      Γ((Scheme.Modules.pullback (pullback.fst A.f t)).obj A.pol, ⊤) :=
    Scheme.Modules.pullbackLocalSection (pullback.fst A.f t) (P.σ i)
  obtain ⟨labels, hlifts⟩ := G34O1Theta.g34ThetaPts_of_retainedFrame w e hTheta A δ P hP
  choose lift _ hact using hlifts
  change ∀ x i, (lift x).act (σ i) = Polarisation.baseScalar A.f t ((labels x).2 (e i)) •
    σ (e.symm ((labels x).1 + e i)) at hact
  refine ⟨{
    σ := fun h ↦ σ (e.symm h)
    basis := (identityFibre_basis_iff A.f A.pol e P.σ).mp
      (retainedPresentation_isSectionBasis w A δ P hP)
    lift := fun h ↦ lift (labels.symm (h, 0))
    dualLift := fun χ ↦ lift (labels.symm (0, χ))
    lift_act := ?_
    dualLift_act := ?_ }, fun i ↦ congrArg σ (e.symm_apply_apply i)⟩
  · intro h h'
    have hone : Polarisation.baseScalar A.f t 1 = 1 := by
      simp only [Polarisation.baseScalar, map_one]
    simpa only [Equiv.apply_symm_apply, AddChar.zero_apply, hone, one_smul] using
      hact (labels.symm (h, 0)) (e.symm h')
  · intro χ h
    simpa only [Equiv.apply_symm_apply, zero_add] using hact (labels.symm (0, χ)) (e.symm h)

theorem jointGraph_exists_adaptedFrame_aux
    {n : ℕ} (m : wtr_Domain 4)
    (hLevel : IsLevelBasis (relativeGroupLawOfGrpObj ℂ X[m].hom) 8 n (jointGraphLevel m n))
    (hCubic : JointGraphCubicProperties m) :
    ∃ F : FramedPolarisedAbelianScheme 8 g34N n ℂ,
      F.toPolarisedAbelianScheme = jointGraphPolarisedFibre m n hLevel hCubic ∧
      F.IsThetaAdapted g34Delta g34FrameIndex := by
  classical
  let A := jointGraphPolarisedFibre m n hLevel hCubic
  let w : (graphCubeFrameAt m).domain := ⟨m, (graphCubeFrameAt m).center_mem⟩
  let j := retainedCubicImmersion w
  have hbase : j ≫ ProjSpace.π ℂ (graphCubeFrameAt m).n = A.f := by
    unfold j retainedCubicImmersion
    rw [Category.assoc, ProjSpace.projectiveSpaceIso_hom_π]
    exact ((graphCubeFrameAt m).chart.2.2 w).choose_spec.2.1
  obtain ⟨Q, _, hQ⟩ := Scheme.Modules.ProjPresentation.exists_projPresentation_pullback_sigma_eq_toProj_eq
    j (ProjSpace.twistingSheafPresentation ℂ (graphCubeFrameAt m).n)
  let P : A.pol.ProjPresentation A.f (graphCubeFrameAt m).n :=
    ⟨Q.σ, Q.toProj, Q.toProj_π.trans hbase, Q.frame, Q.app_ratio_smul⟩
  have hP : P.toProj = j := hQ.trans (Category.comp_id _)
  have hclosed : IsClosedImmersion P.toProj := by
    rw [hP]
    let k := ((graphCubeFrameAt m).chart.2.2 w).choose
    let iso := ProjSpace.projectiveSpaceIso ℂ (graphCubeFrameAt m).n
    haveI : IsClosedImmersion k := ((graphCubeFrameAt m).chart.2.2 w).choose_spec.1
    haveI : IsIso iso.hom := iso.isIso_hom
    exact IsClosedImmersion.comp k iso.hom
  let δ : Over.mk A.f ≅ X[w.val] := Iso.refl _
  have hcompare : P.toProj = δ.hom.left ≫ retainedCubicImmersion w := hP.trans (Category.id_comp _).symm
  obtain ⟨e, hTheta⟩ := (graphCubeFrameAt m).thetaPresentation
  obtain ⟨F, hF⟩ := jointGraphSchrodingerFrame_of_retainedPresentation_aux w e hTheta A δ P hcompare
  have hb := retainedPresentation_isSectionBasis w A δ P hcompare
  have reindex {N : ℕ} (hN : N = g34N) (P' : A.pol.ProjPresentation A.f N)
      (hci : IsClosedImmersion P'.toProj) (hσ : Scheme.Modules.IsSectionBasis A.f A.pol P'.σ)
      (e' : Fin (N + 1) ≃ (Fin 8 → ZMod 3))
      (h : ∀ i, F.σ (e' i) = Scheme.Modules.pullbackLocalSection
        (pullback.fst A.f (𝟙 CSpec)) (P'.σ i)) :
      ∃ F' : FramedPolarisedAbelianScheme 8 g34N n ℂ,
        F'.toPolarisedAbelianScheme = A ∧ F'.IsThetaAdapted g34Delta g34FrameIndex := by
    subst N
    let Y : FramedPolarisedAbelianScheme 8 g34N n ℂ := ⟨A, P', hci, hσ⟩
    obtain ⟨R, hRci, hRbasis, hRσ⟩ := Y.reframe_perm (g34FrameIndex.trans e'.symm)
    refine ⟨⟨A, R, hRci, hRbasis⟩, rfl, F, fun i ↦ ?_⟩
    have hi := h (e'.symm (g34FrameIndex i))
    rw [Equiv.apply_symm_apply] at hi
    exact hi.trans (congrArg (Scheme.Modules.pullbackLocalSection
      (pullback.fst A.f (𝟙 CSpec))) (hRσ i).symm)
  exact reindex (g34_graphCubeFrameAt_rank m) P hclosed hb e hF

section NativeGenerator

open HodgeLean.Adapters
open scoped TensorProduct

local notation "Λ₀" => weil_period_Lattice (Fin 4 ⊕ Fin 4)
local notation "E₀" => weil_period_E (weil_period_diag 3 1)
private abbrev markedRoot : Λ₀ →+ Λ₀ := weil_period_omega.toAddMonoidHom

private theorem rootPreservesFiltration (m : wtr_Domain 4) :
    filtration m ≤ (filtration m).comap (b2_cplxMap markedRoot) :=
  fun x hx ↦ weil_period_omega_preserves _ _ ⟨x, hx, rfl⟩

private theorem rootQuotient_trace (m : wtr_Domain 4) :
    LinearMap.trace ℂ _ ((filtration m).mapQ (filtration m) (b2_cplxMap markedRoot)
      (rootPreservesFiltration m)) = 0 := by
  let F : Submodule ℂ (ℂ ⊗[ℤ] Λ₀) := filtration m
  let lift := F.mkQ.comp graphQuotientLift
  have hs : Function.Surjective lift := by
    intro q
    obtain ⟨x, rfl⟩ := F.mkQ_surjective q
    exact ⟨graphQuotientCoordinates m x,
      ((Submodule.Quotient.eq F).mpr (graphQuotientCoordinates_remainder_mem m x)).symm⟩
  have hr : 2 * Module.finrank ℂ ((ℂ ⊗[ℤ] Λ₀) ⧸ F) = Module.finrank ℤ Λ₀ :=
    b2_two_mul_finrank F (graphPolarization_weightOne m)
  have he : Module.finrank ℂ Cover = Module.finrank ℂ ((ℂ ⊗[ℤ] Λ₀) ⧸ F) := by
    simp only [weil_period_lattice_rank, Fintype.card_sum, Fintype.card_fin] at hr
    rw [Module.finrank_fintype_fun_eq_card, Fintype.card_sum, Fintype.card_fin]
    omega
  let e := LinearEquiv.ofBijective lift
    ⟨(LinearMap.injective_iff_surjective_of_finrank_eq_finrank he).mpr hs, hs⟩
  let b := (Pi.basisFun ℂ (Fin 4 ⊕ Fin 4)).map e
  let k : ℂ := Complex.I * (Real.sqrt 3 : ℂ)
  let coeff : Fin 4 ⊕ Fin 4 → ℂ := Sum.elim (fun _ ↦ k) (fun _ ↦ -k)
  let M := F.mapQ F (b2_cplxMap markedRoot) (rootPreservesFiltration m)
  have hb (i : Fin 4 ⊕ Fin 4) :
      b i = F.mkQ (Sum.elim (weil_period_eigen (weil_period_normalization 3 1) 1 ∘ Sum.inl)
        (weil_period_eigen (weil_period_normalization 3 1) (-1) ∘ Sum.inr) i) := by
    change F.mkQ (graphQuotientLift (Pi.basisFun ℂ (Fin 4 ⊕ Fin 4) i)) = _
    congr 1
    cases i <;> simp [graphQuotientLift, Pi.basisFun_apply, Pi.single_apply]
  have hM (i : Fin 4 ⊕ Fin 4) : M (b i) = coeff i • b i := by
    rw [hb]
    cases i with
    | inl i =>
      let x : ℂ ⊗[ℤ] Λ₀ := weil_period_eigen (weil_period_normalization 3 1) 1 (Sum.inl i)
      change F.mkQ (weil_period_omegaC x) = k • F.mkQ x
      have hx : weil_period_omegaC x = k • x := by
        simpa only [x, k, one_mul] using
          weil_period_omegaC_eigen (weil_period_normalization 3 1) 1 (Or.inl rfl) (Sum.inl i)
      exact (congrArg F.mkQ hx).trans (F.mkQ.map_smul k x)
    | inr i =>
      let x : ℂ ⊗[ℤ] Λ₀ := weil_period_eigen (weil_period_normalization 3 1) (-1) (Sum.inr i)
      change F.mkQ (weil_period_omegaC x) = (-k) • F.mkQ x
      have hx : weil_period_omegaC x = (-k) • x := by
        simpa only [x, k, neg_one_mul, neg_mul, one_mul] using
          weil_period_omegaC_eigen (weil_period_normalization 3 1) (-1) (Or.inr rfl) (Sum.inr i)
      exact (congrArg F.mkQ hx).trans (F.mkQ.map_smul (-k) x)
  change LinearMap.trace ℂ _ M = 0
  rw [LinearMap.trace_eq_matrix_trace ℂ b, Matrix.trace]
  have hdiag (i : Fin 4 ⊕ Fin 4) : Matrix.diag (LinearMap.toMatrix b b M) i = coeff i := by
    simp [Matrix.diag_apply, LinearMap.toMatrix_apply, hM]
  simp only [hdiag, Fintype.sum_sum_type, coeff, Sum.elim_inl, Sum.elim_inr,
    Finset.sum_const, Finset.card_univ, Fintype.card_fin]
  exact (nsmul_add k (-k) 4).symm.trans (by simp)

private theorem rootTorus_square (F : Submodule ℂ (ℂ ⊗[ℤ] Λ₀))
    (hF : F ≤ F.comap (b2_cplxMap markedRoot)) :
    let T := b2_torusHom F F markedRoot hF
    ∀ t, T (T t) + 3 • t = 0 := by
  let M := F.mapQ F (b2_cplxMap markedRoot) hF
  dsimp only
  intro t
  obtain ⟨q, rfl⟩ := QuotientAddGroup.mk_surjective t
  obtain ⟨x, rfl⟩ := F.mkQ_surjective q
  have hC : (b2_cplxMap markedRoot).comp (b2_cplxMap markedRoot) =
      (-3 : ℤ) • LinearMap.id := by
    change (weil_period_omegaC (ι := Fin 4 ⊕ Fin 4)).comp weil_period_omegaC = _
    rw [weil_period_omegaC, ← LinearMap.baseChange_comp, weil_period_omega_square,
      LinearMap.baseChange_smul, LinearMap.baseChange_id]
  let mk := QuotientAddGroup.mk' (b2_latticeMap Λ₀ F).range
  change mk (M (M (F.mkQ x))) + (3 : ℕ) • mk (F.mkQ x) = 0
  have hq : M (M (F.mkQ x)) = (-3 : ℤ) • F.mkQ x := by
    change F.mkQ (((b2_cplxMap markedRoot).comp (b2_cplxMap markedRoot)) x) = _
    rw [hC, LinearMap.smul_apply, LinearMap.id_apply, map_zsmul]
  rw [hq, map_zsmul]
  simp only [neg_zsmul, ofNat_zsmul, neg_add_cancel]

open scoped CategoryTheory.MonObj

private theorem recoveredGraphGroup {A : Scheme} (f : A ⟶ CSpec) (G : GrpObj (Over.mk f)) :
    (@relativeGroupLawOfGrpObj ℂ _ A f G).grpObjOverMk = G := by
  letI := G
  let L := relativeGroupLawOfGrpObj ℂ f
  apply GrpObj.ext
  apply MonObj.ext
  let Y := Over.mk f
  apply (overHomEquivSchemeHomOver (MonoidalCategoryStruct.tensorObj Y Y) f).injective
  rw [L.grpObjOverMk_mul_eq, relativeGroupLawOfGrpObj_mul]
  change overHomToSchemeHomOver (CartesianMonoidalCategory.fst Y Y *
    CartesianMonoidalCategory.snd Y Y) = _
  exact congrArg overHomToSchemeHomOver (MonObj.mul_eq_mul Y).symm

private theorem graphPoint_nsmul {A : Scheme} (f : A ⟶ CSpec) [GrpObj (Over.mk f)]
    (p : ComplexPoint (Over.mk f)) (n : ℕ) :
    (relativeGroupLawOfGrpObj ℂ f).nsmul (𝟙 CSpec) n (overHomToSchemeHomOver p) =
      overHomToSchemeHomOver (p ^ n) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [RelativeGroupLaw.nsmul_succ, ih, relativeGroupLawOfGrpObj_mul,
      schemeHomOverToOverHom_overHomToSchemeHomOver, pow_succ]

private theorem graphExponential_of_relativeGroup {S : Scheme} (f : S ⟶ CSpec)
    [IsIntegral S] [G : GrpObj (Over.mk f)]
    [SmoothOfRelativeDimension (TopologicalSpace.dim S) (Over.mk f).hom]
    (a : Over.mk f ⟶ Over.mk f)
    (A : Module.End ℂ (Fin (TopologicalSpace.dim S) → ℂ))
    (ha : ∀ v, Point.map a (complexExponential (Over.mk f) (TopologicalSpace.dim S) v).toMul =
      (complexExponential (Over.mk f) (TopologicalSpace.dim S) (A v)).toMul) :
    letI := (relativeGroupLawOfGrpObj ℂ f).grpObjOverMk
    ∀ v, Point.map a (complexExponential (Over.mk f) (TopologicalSpace.dim S) v).toMul =
      (complexExponential (Over.mk f) (TopologicalSpace.dim S) (A v)).toMul := by
  rw [recoveredGraphGroup f G]
  exact ha

private def rootThetaFor (m : wtr_Domain 4) (fibres : wtr_Domain 4 → wtr_Variety 4)
    (h : fibres = weil_period_fibre 3 1 (by norm_num)) :
    b2_torus Λ₀ (filtration m) ≃ₜ ComplexPoint (fibres m).X := by
  rw [h]
  exact b5_thetaEquiv Λ₀ (filtration m) (graphPolarization_weightOne m) E₀
    (graphPolarization_riemann m)

set_option maxRecDepth 4000 in
private theorem markedAction_of_periods {Y : Over CSpec} [GrpObj Y] [IsIntegral Y.left]
    [Smooth Y.hom] [IsProjective Y.hom] (a : Y ⟶ Y) (e : Λ₀ ≃+ b2_abelianLattice Y)
    (h : ∀ x l, abelianPeriodEquiv Y (homPullback a 1 x) (e l) =
      abelianPeriodEquiv Y x (e (markedRoot l))) :
    CupProductOfNatural.sheafPullbackLinear (TopCat.ofHom (Point.continuousMap a)) 1 =
      b4b_cohomologyAction Λ₀ Y e markedRoot := by
  let f := TopCat.ofHom (Point.continuousMap a)
  have hpull : CupProductOfNatural.sheafPullbackLinear f 1 = homPullback a 1 := by
    apply LinearMap.ext
    intro x
    apply (cupComparison Y 1).injective
    have hComparison := CupProductOfNatural.cupComparison_sheafPullback (X := Y) (Y := Y) f 1 x
    refine hComparison.trans ?_
    simp only [homPullback, LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.apply_symm_apply, f]
  rw [hpull]
  apply LinearMap.ext
  intro x
  apply (abelianPeriodEquiv Y).injective
  apply AddMonoidHom.ext
  intro l
  obtain ⟨l, rfl⟩ := e.surjective l
  rw [h]
  simp [b4b_cohomologyAction, b4b_periodPrecomp]

private theorem rootPointMap_properties {Y : Over CSpec} [GrpObj Y]
    {T : Type} [AddCommGroup T] (θ : T ≃ ComplexPoint Y) (r : T →+ T) (a : Y ⟶ Y)
    (hzero : θ 0 = 1) (hadd : ∀ t u, θ (t + u) = θ t * θ u)
    (hact : ∀ t, Point.map a (θ t) = θ (r t)) (hsquare : ∀ t, r (r t) + 3 • t = 0) :
    (∀ p q, Point.map a (p * q) = Point.map a p * Point.map a q) ∧
    (∀ p, Point.map a (Point.map a p) * p ^ 3 = 1) := by
  have hnsmul (t : T) (n : ℕ) : θ (n • t) = θ t ^ n := by
    induction n with
    | zero => simpa only [zero_nsmul, pow_zero] using hzero
    | succ n ih => rw [succ_nsmul, hadd, ih, pow_succ]
  constructor
  · intro p q
    obtain ⟨t, rfl⟩ := θ.surjective p
    obtain ⟨u, rfl⟩ := θ.surjective q
    rw [← hadd, hact, map_add, hadd, hact, hact]
  · intro p
    obtain ⟨t, rfl⟩ := θ.surjective p
    rw [hact, hact, ← hnsmul, ← hadd, hsquare]
    exact hzero

set_option maxHeartbeats 400000 in
set_option maxRecDepth 4000 in
private theorem exists_rootOnMarkedModel (m : wtr_Domain 4)
    (fibres : wtr_Domain 4 → wtr_Variety 4)
    (h : fibres = weil_period_fibre 3 1 (by norm_num)) :
    let P := fibres m
    let Y := P.X
    letI := P.grp
    letI := P.integral
    letI := P.smooth
    letI := P.projective
    let V := Fin (TopologicalSpace.dim Y.left) → ℂ
    let θ := rootThetaFor m fibres h
    let T := b2_torusHom (filtration m) (filtration m) markedRoot (rootPreservesFiltration m)
    ∃ (a : Y ⟶ Y) (A : V →ₗ[ℂ] V),
      (∀ t, Point.map a (θ t) = θ (T t)) ∧
      CupProductOfNatural.sheafPullbackLinear (TopCat.ofHom (Point.continuousMap a)) 1 = P.W.J ∧
      (∀ p q, Point.map a (p * q) = Point.map a p * Point.map a q) ∧
      (∀ p, Point.map a (Point.map a p) * p ^ 3 = 1) ∧
      (∀ v, Point.map a (complexExponential Y (TopologicalSpace.dim Y.left) v).toMul =
        (complexExponential Y (TopologicalSpace.dim Y.left) (A v)).toMul) ∧
      LinearMap.trace ℂ V A = 0 := by
  subst fibres
  let F : Submodule ℂ (ℂ ⊗[ℤ] Λ₀) := filtration m
  let hF := graphPolarization_weightOne m
  let hE := graphPolarization_riemann m
  let Y := b5_model Λ₀ F hF E₀
  letI : GrpObj Y := b5_groupObj Λ₀ F hF E₀ hE
  letI : IsCommMonObj Y := b5_commutative Λ₀ F hF E₀ hE
  letI : IsIntegral Y.left := b5_integral Λ₀ F hF E₀ hE
  letI : Smooth Y.hom := b5_smooth Λ₀ F hF E₀ hE
  letI : IsProjective Y.hom := b5_projective Λ₀ F hF E₀ hE
  let D := b5_periodLinearEquiv Λ₀ F hF E₀ hE
  let c := b2_coord ((ℂ ⊗[ℤ] Λ₀) ⧸ F)
  let e := c.trans D
  let M := F.mapQ F (b2_cplxMap markedRoot) (rootPreservesFiltration m)
  let A := e.toLinearMap ∘ₗ (M ∘ₗ e.symm.toLinearMap)
  let θ := b5_thetaEquiv Λ₀ F hF E₀ hE
  let T := b2_torusHom F F markedRoot (rootPreservesFiltration m)
  let period := b5_periodEquiv Λ₀ F hF E₀ hE
  have hA (l : Λ₀) : A (period l) = (period (markedRoot l) : Fin (TopologicalSpace.dim Y.left) → ℂ) := by
    change e (M (e.symm (e (b2_latticeMap Λ₀ F l)))) = e (b2_latticeMap Λ₀ F (markedRoot l))
    rw [e.symm_apply_apply]
    rfl
  have hlat : ∀ v ∈ abelianPeriodLattice Y, A v ∈ abelianPeriodLattice Y := by
    intro v hv
    obtain ⟨l, hl⟩ := period.surjective ⟨v, hv⟩
    rw [← show (period l : Fin (TopologicalSpace.dim Y.left) → ℂ) = v from congrArg Subtype.val hl, hA]
    exact (period (markedRoot l)).property
  obtain ⟨a, ha⟩ := spec_exists_abelianEnd_of_lattice Y (gagam_hAlg Y) A hlat
  have hθexp (q : (ℂ ⊗[ℤ] Λ₀) ⧸ F) :
      θ (QuotientAddGroup.mk q) = (complexExponential Y (TopologicalSpace.dim Y.left) (e q)).toMul :=
    (b5_theta_descent Λ₀ F hF E₀ hE q).trans (s0_theta_cover_exponential Λ₀ F hF E₀ hE (c q))
  have hact (t : b2_torus Λ₀ F) : Point.map a.hom (θ t) = θ (T t) := by
    obtain ⟨q, rfl⟩ := QuotientAddGroup.mk_surjective t
    change Point.map a.hom (θ (QuotientAddGroup.mk q)) = θ (QuotientAddGroup.mk (M q))
    rw [hθexp, hθexp, ← ha]
    change _ = (complexExponential Y (TopologicalSpace.dim Y.left) (e (M q))).toMul
    simp only [A, LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.symm_apply_apply]
  obtain ⟨hzero, hadd, -⟩ := b5_group Λ₀ F hF E₀ hE
  have hzero : θ 0 = 1 := hzero
  have hadd (t u : b2_torus Λ₀ F) : θ (t + u) = θ t * θ u := hadd t u
  have hgroup := rootPointMap_properties (Y := Y) θ.toEquiv T a.hom hzero hadd hact
    (rootTorus_square F (rootPreservesFiltration m))
  refine ⟨a.hom, A, hact, ?_, hgroup.1, hgroup.2, fun v ↦ (ha v).symm, ?_⟩
  · have hPeriod := Library.Abelian.ModelHomPullback.b5_homPullback_period
      Λ₀ Λ₀ F hF E₀ hE F hF E₀ hE markedRoot (rootPreservesFiltration m) a.hom hact
    have hp := markedAction_of_periods (Y := Y) a.hom period hPeriod
    simp only [weil_period_fibre, weil_marked_torus]
    exact hp
  · change LinearMap.trace ℂ _ (e.toLinearMap ∘ₗ (M ∘ₗ e.symm.toLinearMap)) = 0
    rw [LinearMap.trace_comp_comm', LinearMap.comp_assoc, e.symm_comp, LinearMap.comp_id]
    exact rootQuotient_trace m

theorem jointGraph_exists_nativeGenerator_aux
    {n : ℕ} (m : wtr_Domain 4)
    (hLevel : IsLevelBasis (relativeGroupLawOfGrpObj ℂ X[m].hom) 8 n (jointGraphLevel m n))
    (hCubic : JointGraphCubicProperties m) :
    let X := jointGraphPolarisedFibre m n hLevel hCubic
    let V := Fin (TopologicalSpace.dim X[m].left) → ℂ
    ∃ (a : X[m] ⟶ X[m]) (A : V →ₗ[ℂ] V),
      (∀ v, Point.map a (jointGraphPoint m v) = jointGraphPoint m (jointGraphRootLift m v)) ∧
      CupProductOfNatural.sheafPullbackLinear (TopCat.ofHom (Point.continuousMap a)) 1 =
        (boundary_g34_universalFamily.univ m).W.J ∧
      (∀ p q,
        overHomToSchemeHomOver (Point.map a (schemeHomOverToOverHom (X.L.mul (𝟙 CSpec)
          (overHomToSchemeHomOver p) (overHomToSchemeHomOver q)))) =
        X.L.mul (𝟙 CSpec) (overHomToSchemeHomOver (Point.map a p))
          (overHomToSchemeHomOver (Point.map a q))) ∧
      SquareRelation X (Point.map a) ∧
      (let Y := Over.mk X.f
       letI : IsIntegral Y.left := (boundary_g34_universalFamily.univ m).integral
       letI : Smooth Y.hom := (boundary_g34_universalFamily.univ m).smooth
       letI : IsProjective Y.hom := (boundary_g34_universalFamily.univ m).projective
       letI := X.L.grpObjOverMk
       ∀ v, Point.map a (complexExponential Y (TopologicalSpace.dim Y.left) v).toMul =
         (complexExponential Y (TopologicalSpace.dim Y.left) (A v)).toMul) ∧
      LinearMap.trace ℂ V A = 0 := by
  let P := boundary_g34_universalFamily.univ m
  let X := jointGraphPolarisedFibre m n hLevel hCubic
  letI : GrpObj X[m] := P.grp
  letI : GrpObj (Over.mk (jointGraphPolarisedFibre m n hLevel hCubic).f) := P.grp
  let θ := theta m
  let T := b2_torusHom (filtration m) (filtration m) markedRoot (rootPreservesFiltration m)
  obtain ⟨a, A, ha, hH, hmul, hsquare, hexp, htrace⟩ :=
    exists_rootOnMarkedModel m boundary_g34_universalFamily.univ boundary_g34_universalFamily_fibres
  have ha (t : b2_torus Λ₀ (filtration m)) : Point.map a (θ t) = θ (T t) := ha t
  refine ⟨a, A, ?_, hH, ?_, ?_, ?_, htrace⟩
  · intro v
    let x := b2_cplxMap markedRoot (graphQuotientLift v)
    have hx : (filtration m).mkQ x =
        (filtration m).mkQ (graphQuotientLift (graphQuotientCoordinates m x)) :=
      (Submodule.Quotient.eq _).mpr (graphQuotientCoordinates_remainder_mem m x)
    exact (ha (QuotientAddGroup.mk ((filtration m).mkQ (graphQuotientLift v)))).trans
      (congrArg (fun q ↦ θ (QuotientAddGroup.mk q)) hx)
  · intro p q
    change overHomToSchemeHomOver (Point.map a (p * q)) =
      overHomToSchemeHomOver (Point.map a p * Point.map a q)
    exact congrArg overHomToSchemeHomOver (hmul p q)
  · intro p
    have hn := graphPoint_nsmul X.f p 3
    change X.L.mul (𝟙 CSpec) (overHomToSchemeHomOver (Point.map a (Point.map a p)))
      (X.L.nsmul (𝟙 CSpec) 3 (overHomToSchemeHomOver p)) = X.L.one (𝟙 CSpec)
    rw [show X.L.nsmul (𝟙 CSpec) 3 (overHomToSchemeHomOver p) =
      overHomToSchemeHomOver (p ^ 3) from hn]
    exact congrArg overHomToSchemeHomOver (hsquare p)
  · letI : IsIntegral X.A := P.integral
    letI : Smooth X.f := P.smooth
    have hDim : SmoothOfRelativeDimension (TopologicalSpace.dim X.A) X.f := inferInstance
    exact @graphExponential_of_relativeGroup _ X.f P.integral P.grp hDim a A hexp

end NativeGenerator

section AnalyticSymmetry

open scoped TensorProduct in
open HodgeLean.Foundations.Program in
private theorem jointThetaFactor_neg (Λ : Type) [AddCommGroup Λ] [Module.Finite ℤ Λ]
    [Module.Free ℤ Λ] (F : Submodule ℂ (ℂ ⊗[ℤ] Λ)) (W : b2_IsWeightOne Λ F)
    (Q : LinearMap.BilinForm ℤ Λ) (l : Λ) (z : b5_V Λ F) :
    b5_factor Λ F W Q (-l) (-z) = b5_factor Λ F W Q l z := by
  have hχ : b5_chi Λ Q (-l) = b5_chi Λ Q l := by
    simp only [b5_chi, b5_refinement, map_neg, Finsupp.neg_apply, neg_mul_neg]
  simp only [b5_factor, hχ, b5_H, map_neg, LinearMap.neg_apply, neg_neg]

open scoped TensorProduct in
open HodgeLean.Foundations.Program in
private def jointThetaSectionNeg (Λ : Type) [AddCommGroup Λ] [Module.Finite ℤ Λ]
    [Module.Free ℤ Λ] (F : Submodule ℂ (ℂ ⊗[ℤ] Λ)) (W : b2_IsWeightOne Λ F)
    (Q : LinearMap.BilinForm ℤ Λ) : b5_sections Λ F W Q 3 ≃ₗ[ℂ] b5_sections Λ F W Q 3 := by
  let S := b5_sections Λ F W Q 3
  let neg (f : S) : S := ⟨fun z ↦ f.val (-z), f.property.1.comp differentiable_id.neg, by
    intro l z
    change f.val (-(z + b5_lattice Λ F l)) = b5_factor Λ F W Q l z ^ 3 * f.val (-z)
    rw [neg_add, ← map_neg (b5_lattice Λ F), f.property.2 (-l) (-z),
      jointThetaFactor_neg]⟩
  have involutive (f : S) : neg (neg f) = f := Subtype.ext (funext fun z ↦ congrArg f.val (neg_neg z))
  exact {
    toFun := neg
    invFun := neg
    left_inv := involutive
    right_inv := involutive
    map_add' := fun _ _ ↦ rfl
    map_smul' := fun _ _ ↦ rfl }

open scoped CategoryTheory.MonObj TensorProduct in
open HodgeLean.Foundations.Program in
private theorem jointGraphPoint_comp_neg (m : wtr_Domain 4) (v : Cover) :
    (jointGraphPoint m v).left ≫
      Polarisation.negMor X[m].hom (relativeGroupLawOfGrpObj ℂ X[m].hom) =
      (jointGraphPoint m (-v)).left := by
  let Λ := weil_period_Lattice (Fin 4 ⊕ Fin 4)
  let Q := weil_period_E (weil_period_diag 3 1)
  let R := weil_period_riemann (weil_period_diag 3 1) (weil_period_normalization 3 1)
    (weil_period_normalization_sign 3 1 (by norm_num)) m
  let B := weil_period_fibre 3 1 (by norm_num)
  let θ (fibres : wtr_Domain 4 → wtr_Variety 4) (h : fibres = B) :
      b2_fiberTorus latticeSystem filtration m ≃ₜ ComplexPoint (fibres m).X := by
    rw [h]
    exact b5_thetaEquiv Λ (filtration m) (weightOne m) Q R
  have hθ (fibres : wtr_Domain 4 → wtr_Variety 4) (h : fibres = B)
      (z : b2_fiberTorus latticeSystem filtration m) :
      (θ fibres h z).left ≫ (ι[(fibres m).X]).left = (θ fibres h (-z)).left := by
    subst fibres
    exact congrArg (fun p : ComplexPoint (B m).X ↦ p.left)
      ((b5_group Λ (filtration m) (weightOne m) Q R).2.2 z).symm
  have hneg : Polarisation.negMor X[m].hom (relativeGroupLawOfGrpObj ℂ X[m].hom) =
      (ι[X[m]]).left := by
    change 𝟙 X[m].left ≫ (ι[X[m]]).left = _
    exact Category.id_comp _
  rw [hneg]
  let q : ((ℂ ⊗[ℤ] Λ) ⧸ filtration m) →+ b2_fiberTorus latticeSystem filtration m :=
    QuotientAddGroup.mk' _
  let z := q ((filtration m).mkQ (graphQuotientLift v))
  have hz : q ((filtration m).mkQ (graphQuotientLift (-v))) = -z :=
    map_neg ((q.comp (filtration m).mkQ.toAddMonoidHom).comp graphQuotientLift.toAddMonoidHom) v
  change (theta m z).left ≫ (ι[X[m]]).left =
    (theta m (q ((filtration m).mkQ (graphQuotientLift (-v))))).left
  rw [hz]
  exact hθ _ boundary_g34_universalFamily_fibres z

open HodgeLean.Foundations.AbelianQuotient HodgeLean.Foundations.Program Module
  AlgebraicGeometry.ComplexProjectiveSpace
  HodgeLean.Foundations.Library.Families.ThetaAmpleComparison
  HodgeLean.Foundations.Library.Families.PolarisedAbelianSchemeCubeThetaComparison
  HodgeLean.Foundations.Library.Families.PolarisedAbelianSchemeCubeThetaReductions in
private theorem jointThetaBasisMap_comp_neg {Y : Over CSpec} [IsIntegral Y.left] [Smooth Y.hom]
    [IsProjective Y.hom] (u : MarkedUniformization Y) (k : Y ⟶ Y)
    (hk : ∀ z, Point.map k (u.cover z) = u.cover (-z))
    (Q : LinearMap.BilinForm ℤ (Fin u.rank → ℤ))
    (R : b2_IsRiemannForm (Fin u.rank → ℤ) u.filtration Q)
    (e : Y ≅ b5_model (Fin u.rank → ℤ) u.filtration u.weightOne Q)
    (he : ∀ z, Point.map e.hom (u.cover (z + 0)) =
      b5_thetaCover (Fin u.rank → ℤ) u.filtration u.weightOne Q R z)
    {N : ℕ} (b : Basis (Fin (N + 1)) ℂ
      (b5_sections (Fin u.rank → ℤ) u.filtration u.weightOne Q 3)) :
    k.left ≫ e.hom.left ≫ thetaBasisMap _ u.filtration u.weightOne Q R b =
      e.hom.left ≫ thetaBasisMap _ u.filtration u.weightOne Q R
        (b.map (jointThetaSectionNeg _ u.filtration u.weightOne Q)) := by
  let Λ := Fin u.rank → ℤ
  let bNeg := b.map (jointThetaSectionNeg Λ u.filtration u.weightOne Q)
  let a := (ProjSpace.projectiveSpaceIso ℂ N).symm
  let T := Over.mk (ProjectiveSpace.toBase (Fin (N + 1)) CSpec)
  haveI : IsProjective T.hom := ⟨⟨⟨N, 𝟙 _, Category.id_comp _⟩⟩⟩
  let g (d : Basis (Fin (N + 1)) ℂ (b5_sections Λ u.filtration u.weightOne Q 3)) : Y ⟶ T :=
    Over.homMk (e.hom.left ≫ thetaBasisMap Λ u.filtration u.weightOne Q R d ≫ a.hom) (by
      change (e.hom.left ≫ thetaBasisMap Λ u.filtration u.weightOne Q R d ≫
        ProjSpace.projectiveSpaceComparison ℂ N) ≫ ProjectiveSpace.toBase (Fin (N + 1)) CSpec = Y.hom
      rw [Category.assoc, Category.assoc, ProjSpace.projectiveSpaceComparison_toBase,
        thetaBasisMap_comp_π, Over.w])
  have hpoint (d : Basis (Fin (N + 1)) ℂ (b5_sections Λ u.filtration u.weightOne Q 3))
      (z : b5_V Λ u.filtration) :
      let v := b54_sectionCoordinates Λ u.filtration u.weightOne Q d z
      ∃ hv : v ≠ 0, (Point.map (g d) (u.cover z)).left = vectorToProjectiveSpace v hv := by
    obtain ⟨hv, hp⟩ := G34GraphMarkedThetaModel.thetaBasisMap_point Λ u.filtration
      u.weightOne Q R d z
    have hez : (u.cover z).left ≫ e.hom.left =
        (b5_thetaCover Λ u.filtration u.weightOne Q R z).left :=
      congrArg (fun p : ComplexPoint (b5_model Λ u.filtration u.weightOne Q) ↦ p.left)
        (by simpa only [add_zero] using he z)
    have ha : (s2_polynomialProjectiveSpaceIso ℂ (Fin (N + 1))).hom = a.hom :=
      G34GraphMarkedThetaModel.polynomialComparison_inv N
    refine ⟨hv, ?_⟩
    change (u.cover z).left ≫ e.hom.left ≫ thetaBasisMap Λ u.filtration u.weightOne Q R d ≫ a.hom = _
    rw [← Category.assoc, hez, ← ha]
    exact hp
  have hmaps : k ≫ g b = g bNeg := by
    apply abq_over_hom_ext_of_point_map
    funext x
    obtain ⟨z, rfl⟩ := u.surjective_cover x
    rw [Point.map_comp_apply, hk]
    apply Over.OverMorphism.ext
    obtain ⟨hv, hp⟩ := hpoint b (-z)
    obtain ⟨hw, hq⟩ := hpoint bNeg z
    have hvalues : b54_sectionCoordinates Λ u.filtration u.weightOne Q b (-z) =
        b54_sectionCoordinates Λ u.filtration u.weightOne Q bNeg z := by
      funext i
      change (b i).val (-z) = (bNeg i).val z
      rw [show bNeg i = jointThetaSectionNeg Λ u.filtration u.weightOne Q (b i) from Basis.map_apply _ _ _]
      rfl
    rw [hp, hq]
    cases hvalues
    rfl
  have h := congrArg (fun f : Y ⟶ T ↦ f.left ≫ a.inv) hmaps
  change (k.left ≫ (e.hom.left ≫ thetaBasisMap Λ u.filtration u.weightOne Q R b ≫ a.hom)) ≫ a.inv =
    (e.hom.left ≫ thetaBasisMap Λ u.filtration u.weightOne Q R bNeg ≫ a.hom) ≫ a.inv at h
  simpa only [Category.assoc, Iso.hom_inv_id, Category.comp_id] using h

set_option maxHeartbeats 400000 in
theorem jointGraph_analyticSymmetry_aux
    {n : ℕ} (m : wtr_Domain 4)
    (hLevel : IsLevelBasis (relativeGroupLawOfGrpObj ℂ X[m].hom) 8 n (jointGraphLevel m n))
    (hCubic : JointGraphCubicProperties m) :
    let X := jointGraphPolarisedFibre m n hLevel hCubic
    Nonempty (AnalyticLineComparison X[m]
      ((Scheme.Modules.pullback (Polarisation.negMor X.f X.L)).obj X.pol) X.pol) := by
  let Y := X[m]
  letI : IsIntegral Y.left := (boundary_g34_universalFamily.univ m).integral
  letI : Smooth Y.hom := (boundary_g34_universalFamily.univ m).smooth
  letI : IsProjective Y.hom := (boundary_g34_universalFamily.univ m).projective
  let L := relativeGroupLawOfGrpObj ℂ Y.hom
  let k : Y ⟶ Y := Over.homMk (Polarisation.negMor Y.hom L) (Polarisation.negMor_over Y.hom L)
  let M := jointGraphCubicLine m
  let Mneg := (Scheme.Modules.pullback k.left).obj M
  obtain ⟨u, _, t, Q, R, e, b, _, _, _, _, hcover, he, _, hJ⟩ :=
    G34GraphMarkedThetaModel.exists_graphMarkedThetaModel m
  obtain ⟨P, hP, _⟩ := G34ReferenceThetaFactor.exists_graphFramePullbackPresentation m
  have hk (z : HodgeLean.Foundations.Program.b5_V (Fin u.rank → ℤ) u.filtration) :
      Point.map k (u.cover z) = u.cover (-z) := by
    obtain ⟨v, rfl⟩ := t.surjective z
    have hpoint (w : Cover) : u.cover (t w) = jointGraphPoint m w := hcover w
    calc
      Point.map k (u.cover (t v)) = Point.map k (jointGraphPoint m v) :=
        congrArg (Point.map k) (hpoint v)
      _ = jointGraphPoint m (-v) := Over.OverMorphism.ext (jointGraphPoint_comp_neg m v)
      _ = u.cover (t (-v)) := (hpoint (-v)).symm
      _ = u.cover (-(t v)) := congrArg u.cover (map_neg t v)
  let bNeg := b.map (jointThetaSectionNeg (Fin u.rank → ℤ) u.filtration u.weightOne Q)
  have hPTheta := hP.trans hJ
  obtain ⟨Pneg, _, hPneg⟩ :=
    HodgeLean.Ported.FLT.AlgebraicGeometry.Scheme.Modules.ProjPresentation.exists_projPresentation_pullback_sigma_eq_toProj_eq
      k.left P
  let P' : Mneg.ProjPresentation Y.hom (graphCubeFrameAt m).n :=
    ⟨Pneg.σ, Pneg.toProj, Pneg.toProj_π.trans (Over.w k), Pneg.frame, Pneg.app_ratio_smul⟩
  have hPnegTheta : P'.toProj = e.hom.left ≫
      HodgeLean.Foundations.Library.Families.PolarisedAbelianSchemeCubeThetaComparison.thetaBasisMap
        (Fin u.rank → ℤ) u.filtration u.weightOne Q R bNeg :=
    hPneg.trans ((congrArg (k.left ≫ ·) hPTheta).trans (jointThetaBasisMap_comp_neg u k hk Q R e he b))
  obtain ⟨target⟩ := Library.Families.ThetaAmpleComparison.referenceFactorCoordinates_of_thetaPresentation
    Y u Q R 0 e b P he hPTheta
  obtain ⟨source⟩ := Library.Families.ThetaAmpleComparison.referenceFactorCoordinates_of_thetaPresentation
    Y u Q R 0 e bNeg P' he hPnegTheta
  exact ⟨{ source := Library.Families.ThetaAmpleComparison.lineOfInvertible
             (hCubic.invertible.pullback k.left)
           target := Library.Families.ThetaAmpleComparison.lineOfInvertible hCubic.invertible
           source_eq := rfl
           target_eq := rfl
           iso := Library.Families.ThetaAmpleComparison.analyticLineIso_of_factorCoordinates
             source.coordinates target.coordinates }⟩

end AnalyticSymmetry

section RosatiFactors

open scoped TensorProduct

local notation "Index" => Fin 4 ⊕ Fin 4
local notation "Λ" => weil_period_Lattice Index
local notation "Ambient" => ℂ ⊗[ℤ] Λ
local notation "r₀" => weil_period_normalization 3 1
local notation "Q" => weil_period_E (weil_period_diag 3 1)
local notation "ωC" => (weil_period_omegaC (ι := Index))

private def signedCoordinates (v : Cover) : Cover :=
  fun i ↦ Sum.elim (fun _ ↦ Complex.I * (Real.sqrt 3 : ℂ))
    (fun _ ↦ -Complex.I * (Real.sqrt 3 : ℂ)) i * v i

private theorem spectral_root (s : ℂ) (hs : s = 1 ∨ s = -1) (i : Index) (v : Ambient) :
    weil_period_spectral s i (ωC v) =
      (s * Complex.I * (Real.sqrt 3 : ℂ)) * weil_period_spectral s i v := by
  have hr : ∀ i : Index, r₀ i ≠ 0 := weil_period_normalization_ne 3 1 (by norm_num)
  have h : (weil_period_spectral s i).comp ωC =
      (s * Complex.I * (Real.sqrt 3 : ℂ)) • weil_period_spectral s i := by
    apply (weil_chart_eigenBasis r₀ hr).ext
    rintro ⟨a, j⟩
    rw [weil_chart_eigenBasis_apply]
    rcases hs with rfl | rfl <;> fin_cases a <;>
      simp [weil_period_omegaC_eigen, weil_period_spectral_eigen, mul_ite]
  exact DFunLike.congr_fun h v

private theorem coordinates_root (m : wtr_Domain 4) (v : Ambient) :
    graphQuotientCoordinates m (ωC v) = signedCoordinates (graphQuotientCoordinates m v) := by
  funext i
  cases i <;>
    simp only [signedCoordinates, graphQuotientCoordinates, LinearMap.pi_apply,
      Sum.elim_inl, Sum.elim_inr, LinearMap.sub_apply, LinearMap.sum_apply,
      LinearMap.smul_apply, smul_eq_mul, spectral_root 1 (Or.inl rfl),
      spectral_root (-1) (Or.inr rfl), one_mul, neg_one_mul, mul_sub, Finset.mul_sum]
  all_goals
    congr 1
    · ring
    · apply Finset.sum_congr rfl
      intro j _
      ring

private theorem coordinates_lift (m : wtr_Domain 4) (v : Cover) :
    graphQuotientCoordinates m (graphQuotientLift v) = v := by
  have hnormalized (s t : ℂ) (i j : Index) :
      (2 * (r₀ i : ℂ))⁻¹ * weil_period_spectral s i (weil_period_eigen r₀ t j) =
        if j = i then (1 + s * t) / 2 else 0 := by
    rw [weil_period_spectral_eigen]
    split_ifs with h
    · subst j
      have hr : (r₀ i : ℂ) ≠ 0 := by
        exact_mod_cast weil_period_normalization_ne 3 1 (by norm_num) i
      field_simp [hr] <;> ring
    · exact mul_zero _
  have heigen (i : Index) :
      graphQuotientCoordinates m
        (Sum.elim (weil_period_eigen r₀ 1 ∘ Sum.inl)
          (weil_period_eigen r₀ (-1) ∘ Sum.inr) i) = Pi.single i 1 := by
    funext j
    cases i <;> cases j <;>
      simp only [graphQuotientCoordinates, Function.comp_apply, LinearMap.pi_apply,
        LinearMap.sub_apply, LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul,
        hnormalized, Sum.elim_inl, Sum.elim_inr, Sum.inl.injEq, Sum.inr.injEq,
        Sum.inl_ne_inr, Sum.inr_ne_inl, ite_false]
    all_goals norm_num [Pi.single_apply, eq_comm]
  rw [graphQuotientLift, LinearMap.sum_apply, map_sum]
  funext j
  simp [heigen, Pi.single_apply, Finset.sum_apply, eq_comm]

private theorem lift_root (m : wtr_Domain 4) (v : Cover) :
    graphQuotientLift (jointGraphRootLift m v) = ωC (graphQuotientLift v) := by
  change graphQuotientLift (graphQuotientCoordinates m (ωC (graphQuotientLift v))) = _
  rw [coordinates_root, coordinates_lift]
  simp only [graphQuotientLift, LinearMap.sum_apply, LinearMap.smulRight_apply,
    LinearMap.proj_apply, map_sum, map_smul]
  apply Finset.sum_congr rfl
  intro i _
  cases i <;>
    simp [signedCoordinates, weil_period_omegaC_eigen, mul_comm, smul_smul]

private theorem periodShift_root (m : wtr_Domain 4) (l : Λ) :
    graphPeriodShift m (weil_period_omega l) = jointGraphRootLift m (graphPeriodShift m l) := by
  change graphQuotientCoordinates m (ωC (b2_incl Λ l)) =
    graphQuotientCoordinates m (ωC (graphQuotientLift (graphPeriodShift m l)))
  rw [coordinates_root, coordinates_root, coordinates_lift]
  rfl

private def graphPairing (l : Λ) (v : Cover) : ℂ :=
  (Q).baseChange ℂ (b2_incl Λ l) (graphQuotientLift v)

private theorem graphPairing_root (m : wtr_Domain 4) (l : Λ) (v : Cover) :
    graphPairing (weil_period_omega l) v = -graphPairing l (jointGraphRootLift m v) := by
  change (Q).baseChange ℂ (b2_incl Λ (weil_period_omega l)) (graphQuotientLift v) =
    -(Q).baseChange ℂ (b2_incl Λ l) (graphQuotientLift (jointGraphRootLift m v))
  rw [lift_root]
  generalize graphQuotientLift v = y
  induction y using TensorProduct.induction_on with
  | zero => simp
  | tmul c y =>
    change (Q).baseChange ℂ (1 ⊗ₜ[ℤ] weil_period_omega l) (c ⊗ₜ[ℤ] y) =
      -(Q).baseChange ℂ (1 ⊗ₜ[ℤ] l) (c ⊗ₜ[ℤ] weil_period_omega y)
    simp only [LinearMap.BilinForm.baseChange_tmul, weil_period_E_omega, neg_smul]
  | add y z hy hz =>
    simp only [map_add, hy, hz, neg_add_rev]
    exact add_comm _ _

private theorem graphFactor_add (m : wtr_Domain 4) (l : Λ) (v w : Cover) :
    graphPolarizationFactor m l (v + w) = graphPolarizationFactor m l v *
      Complex.exp (2 * Real.pi * Complex.I * graphPairing l w) := by
  unfold graphPolarizationFactor graphPairing
  rw [add_right_comm v w, map_add, map_add, mul_add, Complex.exp_add]
  exact (mul_assoc _ _ _).symm

private def normalizedMumfordFactor (m : wtr_Domain 4) (l k : Λ) (v w : Cover) : ℂ :=
  (graphPolarizationFactor m (l + k) (v + w) /
    (graphPolarizationFactor m l v * graphPolarizationFactor m k w)) ^ 3

private theorem cube_div_product (x y z : ℂ) :
    (x / (y * z)) ^ 3 = x ^ 3 * ((y ^ 3)⁻¹ * (z ^ 3)⁻¹) := by
  rw [div_pow, mul_pow, div_eq_mul_inv, mul_inv_rev, mul_comm (z ^ 3)⁻¹ (y ^ 3)⁻¹]

private theorem normalizedMumfordFactor_exp (m : wtr_Domain 4) (l k : Λ) (v w : Cover) :
    normalizedMumfordFactor m l k v w =
      Complex.exp (2 * Real.pi * Complex.I *
        (graphPairing l (w + graphPeriodShift m k) + graphPairing k v)) ^ 3 := by
  have hne (b : Λ) (z : Cover) : graphPolarizationFactor m b z ≠ 0 :=
    mul_ne_zero (b5_chi Λ Q b).coe_ne_zero (Complex.exp_ne_zero _)
  unfold normalizedMumfordFactor
  rw [graphPolarizationFactor_cocycle, add_assoc, graphFactor_add m l v,
    add_comm v w, graphFactor_add m k w, mul_add, Complex.exp_add]
  congr 1
  apply (div_eq_iff (mul_ne_zero (hne l v) (hne k w))).2
  ac_rfl

private theorem normalizedMumfordFactor_root (m : wtr_Domain 4) (l k : Λ) (v w : Cover) :
    normalizedMumfordFactor m l (weil_period_omega k) v (jointGraphRootLift m w) =
      normalizedMumfordFactor m (-weil_period_omega l) k (-jointGraphRootLift m v) w := by
  have hrootAdd (x y : Cover) : jointGraphRootLift m x + jointGraphRootLift m y =
      jointGraphRootLift m (x + y) := by
    simp only [jointGraphRootLift, map_add]
  have hnegL (b : Λ) (z : Cover) : graphPairing (-b) z = -graphPairing b z := by
    simp only [graphPairing, map_neg, LinearMap.neg_apply]
  have hnegR (b : Λ) (z : Cover) : graphPairing b (-z) = -graphPairing b z := by
    simp only [graphPairing, map_neg]
  rw [normalizedMumfordFactor_exp, normalizedMumfordFactor_exp, periodShift_root,
    hrootAdd, hnegL, graphPairing_root m k v, graphPairing_root m l (w + graphPeriodShift m k),
    neg_neg, hnegR]

private theorem normalizedMumfordFactor_root_opposite (m : wtr_Domain 4)
    (l k : Λ) (v w : Cover) :
    normalizedMumfordFactor m l (-weil_period_omega k) v (-jointGraphRootLift m w) =
      normalizedMumfordFactor m (weil_period_omega l) k (jointGraphRootLift m v) w := by
  have hswap (b c : Λ) (x y : Cover) :
      normalizedMumfordFactor m b c x y = normalizedMumfordFactor m c b y x := by
    simp only [normalizedMumfordFactor, add_comm, mul_comm]
  exact (hswap _ _ _ _).trans ((normalizedMumfordFactor_root m k l w v).symm.trans
    (hswap _ _ _ _))

end RosatiFactors

section RosatiUniformization

open AlgebraicGeometry.ComplexPoint HodgeLean.Adapters MonoidalCategory
open HodgeLean.Foundations.Library.Families.ThetaAmpleComparison
open scoped TensorProduct CategoryTheory.MonObj

local notation "Λ" => weil_period_Lattice (Fin 4 ⊕ Fin 4)
local notation "Q" => weil_period_E (weil_period_diag 3 1)

private def graphCoverCoordinates (m : wtr_Domain 4) :
    Cover ≃ₗ[ℂ] b5_V Λ (filtration m) := by
  let F := filtration m
  let coord := b2_coord ((ℂ ⊗[ℤ] Λ) ⧸ F)
  have hsurj : Function.Surjective (graphThetaCoordinates m) := by
    intro w
    obtain ⟨a, ha⟩ := F.mkQ_surjective (coord.symm w)
    let v := graphQuotientCoordinates m a
    have hv : F.mkQ a = F.mkQ (graphQuotientLift v) :=
      (Submodule.Quotient.eq F).mpr (graphQuotientCoordinates_remainder_mem m a)
    exact ⟨v, (congrArg coord (hv.symm.trans ha)).trans (coord.apply_symm_apply w)⟩
  have hd : Module.finrank ℂ ((ℂ ⊗[ℤ] Λ) ⧸ F) = 8 := by
    have h : 2 * Module.finrank ℂ ((ℂ ⊗[ℤ] Λ) ⧸ F) = Module.finrank ℤ Λ :=
      b2_two_mul_finrank F (graphPolarization_weightOne m)
    have hΛ : Module.finrank ℤ Λ = 16 := by
      simp only [weil_period_lattice_rank, Fintype.card_sum, Fintype.card_fin]
    omega
  have heq : Module.finrank ℂ Cover = Module.finrank ℂ (b5_V Λ F) := by
    change Module.finrank ℂ Cover =
      Module.finrank ℂ (Fin (Module.finrank ℂ ((ℂ ⊗[ℤ] Λ) ⧸ F)) → ℂ)
    rw [hd, Module.finrank_fin_fun, Module.finrank_fintype_fun_eq_card]
    simp only [Fintype.card_sum, Fintype.card_fin]
  exact LinearEquiv.ofBijective (graphThetaCoordinates m)
    ⟨(LinearMap.injective_iff_surjective_of_finrank_eq_finrank heq).mpr hsurj, hsurj⟩

private theorem graphPoint_exponential (m : wtr_Domain 4) :
    ∃ c : Cover ≃ₗ[ℂ] (Fin (TopologicalSpace.dim X[m].left) → ℂ),
      ∀ v, jointGraphPoint m v =
        (complexExponential X[m] (TopologicalSpace.dim X[m].left) (c v)).toMul := by
  let F := filtration m
  let W := graphPolarization_weightOne m
  let R := graphPolarization_riemann m
  let thetaFor (fibres : wtr_Domain 4 → wtr_Variety 4)
      (hf : fibres = weil_period_fibre 3 1 (by norm_num)) :
      b2_fiberTorus (B := wtr_Domain 4) latticeSystem filtration m ≃ₜ
        ComplexPoint (fibres m).X := by
    rw [hf]
    exact b5_thetaEquiv Λ F W Q R
  suffices h : ∀ (fibres : wtr_Domain 4 → wtr_Variety 4)
      (hf : fibres = weil_period_fibre 3 1 (by norm_num)),
      ∃ c : Cover ≃ₗ[ℂ] (Fin (TopologicalSpace.dim (fibres m).X.left) → ℂ),
        ∀ v, thetaFor fibres hf (QuotientAddGroup.mk (F.mkQ (graphQuotientLift v))) =
          (complexExponential (fibres m).X (TopologicalSpace.dim (fibres m).X.left) (c v)).toMul by
    exact h _ boundary_g34_universalFamily_fibres
  intro fibres hf
  subst fibres
  refine ⟨(graphCoverCoordinates m).trans (b5_periodLinearEquiv Λ F W Q R), fun v ↦ ?_⟩
  exact (b5_theta_descent Λ F W Q R (F.mkQ (graphQuotientLift v))).trans
    (s0_theta_cover_exponential Λ F W Q R (graphThetaCoordinates m v))

private theorem graphPoint_period (m : wtr_Domain 4) (v : Cover)
    (h : jointGraphPoint m 0 = jointGraphPoint m v) :
    ∃ l : Λ, v = graphPeriodShift m l := by
  let F : Submodule ℂ (ℂ ⊗[ℤ] Λ) := filtration m
  have hq : (QuotientAddGroup.mk (F.mkQ (graphQuotientLift v)) : b2_torus Λ F) = 0 := by
    have hv := (theta m).injective h.symm
    change (QuotientAddGroup.mk (F.mkQ (graphQuotientLift v)) : b2_torus Λ F) =
      QuotientAddGroup.mk (F.mkQ (graphQuotientLift 0)) at hv
    exact hv.trans (by rw [map_zero, map_zero, QuotientAddGroup.mk_zero])
  have hmem : F.mkQ (graphQuotientLift v) ∈ (b2_latticeMap Λ F).range :=
    (QuotientAddGroup.eq_zero_iff (F.mkQ (graphQuotientLift v))).mp hq
  obtain ⟨l, hl⟩ := hmem
  refine ⟨l, (graphCoverCoordinates m).injective ?_⟩
  change graphThetaCoordinates m v = graphThetaCoordinates m (graphPeriodShift m l)
  have hShift := BoundaryPeriodPolarizationProofs.graphThetaCoordinates_add_shift m l 0
  simp only [zero_add, map_zero] at hShift
  exact (congrArg (b2_coord _) hl.symm).trans hShift.symm

private theorem markedGraphLift (m : wtr_Domain 4) {Y : Over CSpec}
    [GrpObj Y] [IsCommMonObj Y] [IsIntegral Y.left] [Smooth Y.hom] [IsProjective Y.hom]
    (f : Y ⟶ X[m]) [IsMonHom f] :
    let u := markedUniformization Y
    ∃ (lift : b5_V (Fin u.rank → ℤ) u.filtration →ₗ[ℂ] Cover)
      (period : (Fin u.rank → ℤ) → Λ),
      (∀ z, Point.map f (u.cover z) = jointGraphPoint m (lift z)) ∧
      ∀ l, lift (b5_lattice _ u.filtration l) = graphPeriodShift m (period l) := by
  classical
  let u := markedUniformization Y
  obtain ⟨c, hc, -⟩ := HodgeLean.Foundations.Library.Families.FLTComplexAdapters.markedUniformization_cover Y
  obtain ⟨g, hg⟩ := graphPoint_exponential m
  obtain ⟨A, hA⟩ := spec_abelianHom_analyticRepresentation f
  let lift := g.symm.toLinearMap ∘ₗ A ∘ₗ c.toLinearEquiv.toLinearMap
  have hLift (z) : Point.map f (u.cover z) = jointGraphPoint m (lift z) := by
    rw [hc, ← hA, hg]
    change _ = (complexExponential X[m] _ (g (g.symm (A (c z))))).toMul
    rw [g.apply_symm_apply]
  have hPeriod (l) : ∃ k : Λ, lift (b5_lattice _ u.filtration l) = graphPeriodShift m k := by
    apply graphPoint_period
    have h := (u.fibres 0 (b5_lattice _ u.filtration l)).mpr ⟨l, (zero_add _).symm⟩
    simpa only [hLift, map_zero] using congrArg (Point.map f) h
  exact ⟨lift, fun l ↦ (hPeriod l).choose, hLift, fun l ↦ (hPeriod l).choose_spec⟩

private theorem jointGraphPoint_add (m : wtr_Domain 4) (v w : Cover) :
    jointGraphPoint m (v + w) = jointGraphPoint m v * jointGraphPoint m w := by
  obtain ⟨g, hg⟩ := graphPoint_exponential m
  rw [hg, hg, hg, map_add]
  exact (congrArg Additive.toMul
    ((complexExponentialHom X[m] (TopologicalSpace.dim X[m].left)).map_add (g v) (g w))).trans
    (toMul_add _ _)

private theorem jointGraphPoint_neg (m : wtr_Domain 4) (v : Cover) :
    jointGraphPoint m (-v) = (jointGraphPoint m v)⁻¹ := by
  obtain ⟨g, hg⟩ := graphPoint_exponential m
  rw [hg, hg, map_neg]
  exact (congrArg Additive.toMul
    ((complexExponentialHom X[m] (TopologicalSpace.dim X[m].left)).map_neg (g v))).trans
    (toMul_neg _)

end RosatiUniformization

section RosatiCoordinates

open MonoidalCategory
open Opposite TopologicalSpace
open HodgeLean.Foundations.LefschetzOneOne
open HodgeLean.Foundations.Library.Families.ThetaAmpleComparison
open HodgeLean.Foundations.Library.Families.ComplexRosatiCocycleSteps
open HodgeLean.Foundations.Library.Families.ComplexRosatiCocycleTools

attribute [local instance] MvPolynomial.gradedAlgebra

private def cocycleCoordinateHom {Y : Over CSpec} [IsIntegral Y.left]
    [Smooth Y.hom] [IsProjective Y.hom] {M N : Y.left.Modules} {u : MarkedUniformization Y}
    {e : (Fin u.rank → ℤ) → b5_V (Fin u.rank → ℤ) u.filtration → ℂ}
    (hM : HasCocycleCoordinates Y M u e) (hN : HasCocycleCoordinates Y N u e) :
    (analytifyModules Y).obj M ⟶ (analytifyModules Y).obj N := by
  let coord (U : Opens (ComplexPoint Y)) := (hM.sections U).trans (hN.sections U).symm
  have hcoord (U : Opens (ComplexPoint Y))
      (s : ((analytifyModules Y).obj M).val.obj (op U)) (z : u.domain 0 U) :
      (hN.sections U (coord U s)).val z = (hM.sections U s).val z :=
    congrArg (fun t : u.cocycleSectionsOn e U ↦ t.val z)
      ((hN.sections U).apply_symm_apply (hM.sections U s))
  let φ (U : Opens (ComplexPoint Y)) :
      ((analytifyModules Y).obj M).val.obj (op U) →ₗ[(analyticRing Y).obj.obj (op U)]
        ((analytifyModules Y).obj N).val.obj (op U) :=
    { toFun := coord U
      map_add' := (coord U).map_add
      map_smul' := by
        intro r s
        apply (hN.sections U).injective
        apply Subtype.ext
        funext z
        change (hN.sections U (coord U (r • s))).val z = (hN.sections U (r • coord U s)).val z
        rw [hcoord, hM.smul, hN.smul, hcoord] }
  refine { val := { app := fun U ↦ ModuleCat.ofHom (φ U.unop), naturality := ?_ } }
  intro U V j
  ext s
  apply (hN.sections V.unop).injective
  apply Subtype.ext
  funext z
  let restricted : ((analytifyModules Y).obj M).val.obj (op V.unop) :=
    ((analytifyModules Y).obj M).val.map j s
  change (hN.sections V.unop (coord V.unop restricted)).val z =
    (hN.sections V.unop (((analytifyModules Y).obj N).val.map j (coord U.unop s))).val z
  exact (hcoord V.unop restricted z).trans ((hM.restrict j.unop.le s z).trans
    ((hN.restrict j.unop.le (coord U.unop s) z).trans
      (hcoord U.unop s ⟨z.val, j.unop.le z.2⟩)).symm)

private def analyticLineIsoOfCocycleCoordinates {Y : Over CSpec} [IsIntegral Y.left]
    [Smooth Y.hom] [IsProjective Y.hom] {M N : Y.left.Modules} {u : MarkedUniformization Y}
    {e : (Fin u.rank → ℤ) → b5_V (Fin u.rank → ℤ) u.filtration → ℂ}
    (hM : HasCocycleCoordinates Y M u e) (hN : HasCocycleCoordinates Y N u e) :
    (analytifyModules Y).obj M ≅ (analytifyModules Y).obj N where
  hom := cocycleCoordinateHom hM hN
  inv := cocycleCoordinateHom hN hM
  hom_inv_id := by
    ext U s
    exact ((hM.sections U.unop).trans (hN.sections U.unop).symm).symm_apply_apply s
  inv_hom_id := by
    ext U s
    exact ((hM.sections U.unop).trans (hN.sections U.unop).symm).apply_symm_apply s

private theorem polynomialPointCoordinates {N : ℕ}
    (q : ComplexPoint (Over.mk (ProjSpace.π ℂ N))) (v : Fin (N + 1) → ℂ) (hv : v ≠ 0)
    (hq : q.left ≫ (s2_polynomialProjectiveSpaceIso ℂ (Fin (N + 1))).hom =
      ComplexProjectiveSpace.vectorToProjectiveSpace v hv)
    (i : Fin (N + 1))
    (hi : q.underlying ∈ Proj.basicOpen
      (MvPolynomial.homogeneousSubmodule (Fin (N + 1)) ℂ) (MvPolynomial.X i)) :
    v i ≠ 0 ∧ ∀ j, Point.evaluate
      (Proj.basicOpen (MvPolynomial.homogeneousSubmodule (Fin (N + 1)) ℂ) (MvPolynomial.X i))
      (Proj.awayToSection _ (MvPolynomial.X i) (ProjSpace.ratio ℂ N i j)) q * v i = v j := by
  let G := MvPolynomial.homogeneousSubmodule (Fin (N + 1)) ℂ
  let ψ (k : Fin (N + 1)) (hk : v k ≠ 0) :=
    s2e_complexPolynomialChartEvaluation v (MvPolynomial.X k)
      (by simpa only [MvPolynomial.eval_X] using hk)
  have hchart (k : Fin (N + 1)) (hk : v k ≠ 0) :
      Spec.map (CommRingCat.ofHom (ψ k hk)) ≫
        Proj.awayι G (MvPolynomial.X k) (MvPolynomial.isHomogeneous_X ℂ k) zero_lt_one = q.left := by
    apply (cancel_mono (s2_polynomialProjectiveSpaceIso ℂ (Fin (N + 1))).hom).mp
    rw [Category.assoc, hq]
    exact BoundaryPeriodPolarizationProofs.complexPolynomialAwayPoint v k hk
  obtain ⟨k, hk⟩ : ∃ k, v k ≠ 0 := not_forall.mp (fun h ↦ hv (funext h))
  have hi' : v i ≠ 0 := by
    intro hz
    have hm := (s2e_polynomial_chart_point_mem v k hk (MvPolynomial.X i)
      (MvPolynomial.isHomogeneous_X ℂ i) zero_lt_one).2
        (by simpa only [MvPolynomial.eval_X] using hz)
    have hv' : MvPolynomial.X i ∈ (q.left (IsLocalRing.closedPoint ℂ)).asHomogeneousIdeal := by
      rw [← hchart k hk]
      exact hm
    exact hi hv'
  refine ⟨hi', fun j ↦ ?_⟩
  rw [Point.evaluate, dif_pos hi]
  change (b56_awayPointHom G q.left (MvPolynomial.X i) hi).hom
    (ProjSpace.ratio ℂ N i j) * v i = v j
  rw [b56_awayPointHom_eq G q.left (MvPolynomial.isHomogeneous_X ℂ i) zero_lt_one hi
    (CommRingCat.ofHom (ψ i hi')) (hchart i hi')]
  have hEval : ψ i hi' (ProjSpace.ratio ℂ N i j) = v j * (v i)⁻¹ := by
    have hden : MvPolynomial.eval v (MvPolynomial.X i) ≠ 0 := by
      simpa only [MvPolynomial.eval_X] using hi'
    exact (s2e_complexPolynomialChartEvaluation_mk v (MvPolynomial.X i) hden
      (MvPolynomial.isHomogeneous_X ℂ i) 1 (MvPolynomial.X j)
      (MvPolynomial.isHomogeneous_X ℂ j)).trans (by simp only [MvPolynomial.eval_X, pow_one])
  change ψ i hi' (ProjSpace.ratio ℂ N i j) * v i = v j
  rw [hEval, mul_assoc, inv_mul_cancel₀ hi', mul_one]

private theorem twistingSheafPresentationOfMap {Z : Scheme} {N : ℕ}
    (p : Z ⟶ Proj (MvPolynomial.homogeneousSubmodule (Fin (N + 1)) ℂ))
    {f : Z ⟶ CSpec} (hp : p ≫ ProjSpace.π ℂ N = f) :
    ∃ P : ((Scheme.Modules.pullback p).obj (ProjSpace.twistingSheaf ℂ N)).ProjPresentation f N,
      P.toProj = p := by
  subst f
  obtain ⟨P, -, hP⟩ := Scheme.Modules.ProjPresentation.exists_projPresentation_pullback_sigma_eq_toProj_eq
    p (ProjSpace.twistingSheafPresentation ℂ N)
  exact ⟨P, hP.trans (Category.comp_id p)⟩

private theorem graphCubicPullbackCoordinates {Y : Over CSpec} [IsIntegral Y.left]
    [Smooth Y.hom] [IsProjective Y.hom] (u : MarkedUniformization Y)
    (m : wtr_Domain 4) (f : Y ⟶ X[m])
    (lift : b5_V (Fin u.rank → ℤ) u.filtration →ₗ[ℂ] Cover)
    (period : (Fin u.rank → ℤ) → weil_period_Lattice (Fin 4 ⊕ Fin 4))
    (hLift : ∀ z, Point.map f (u.cover z) = jointGraphPoint m (lift z))
    (hPeriod : ∀ l, lift (b5_lattice _ u.filtration l) = graphPeriodShift m (period l)) :
    Nonempty (HasCocycleCoordinates Y ((Scheme.Modules.pullback f.left).obj (jointGraphCubicLine m))
      u (fun l z ↦ graphPolarizationFactor m (period l) (lift z) ^ 3)) := by
  let c := graphCubeFrameAt m
  let w : c.domain := ⟨m, c.center_mem⟩
  let p := f.left ≫ retainedCubicImmersion (b := m) w
  have hp : p ≫ ProjSpace.π ℂ c.n = Y.hom := by
    change (f.left ≫ (((c.chart.2.2 w).choose) ≫ (ProjSpace.projectiveSpaceIso ℂ c.n).hom))
      ≫ ProjSpace.π ℂ c.n = _
    rw [Category.assoc, Category.assoc, ProjSpace.projectiveSpaceIso_hom_π,
      (c.chart.2.2 w).choose_spec.2.1]
    exact Over.w f
  obtain ⟨P, hP⟩ := twistingSheafPresentationOfMap p hp
  let a : Y ⟶ Over.mk (ProjSpace.π ℂ c.n) := Over.homMk P.toProj P.toProj_π
  let T := fun z ↦ c.values (w, lift z)
  have hT : ∀ j, Differentiable ℂ (fun z ↦ T z j) := by
    have hHol : ContMDiff 𝓘(ℂ, Cover) 𝓘(ℂ, Fin (c.n + 1) → ℂ) ω
        (fun v : Cover ↦ c.values (w, v)) :=
      c.holomorphic.comp (contMDiff_const.prodMk contMDiff_id)
    have hd := (contMDiff_iff_contDiff.mp hHol).differentiable (by decide)
    intro j
    exact (differentiable_apply j).comp (hd.comp lift.toContinuousLinearMap.differentiable)
  have hPoint (z) : ∃ hz : T z ≠ 0,
      (Point.map a (u.cover z)).left ≫ (s2_polynomialProjectiveSpaceIso ℂ (Fin (c.n + 1))).hom =
        ComplexProjectiveSpace.vectorToProjectiveSpace (T z) hz := by
    obtain ⟨hz, hj⟩ := (c.chart.2.2 w).choose_spec.2.2 (lift z)
    refine ⟨hz, ?_⟩
    change ((u.cover z).left ≫ P.toProj) ≫ _ = _
    rw [hP, show p = f.left ≫ retainedCubicImmersion (b := m) w from rfl, ← Category.assoc,
      show (u.cover z).left ≫ f.left = (jointGraphPoint m (lift z)).left from
        congrArg (fun q : ComplexPoint X[m] ↦ q.left) (hLift z)]
    change ((jointGraphPoint m (lift z)).left ≫
      ((c.chart.2.2 w).choose ≫ (ProjSpace.projectiveSpaceIso ℂ c.n).hom)) ≫ _ = _
    simpa only [Category.assoc, G34RetainedCubicMarkedComparison.retainedCubic_projectiveComparisons_comp,
      Category.comp_id] using hj
  have hChart (i z) (hz : z ∈ u.chartDomain P i) :=
    polynomialPointCoordinates (Point.map a (u.cover z)) (T z) (hPoint z).choose
      (hPoint z).choose_spec i hz
  obtain ⟨coord⟩ := u.nonempty_hasCocycleCoordinates_of_lift P T
    (fun l z ↦ graphPolarizationFactor m (period l) (lift z) ^ 3) hT
    (fun l z ↦ by
      change c.values (w, lift (z + b5_lattice _ u.filtration l)) = _
      rw [map_add, hPeriod]
      exact c.chart.2.1 w (period l) (lift z))
    (fun i z hz ↦ (hChart i z hz).1)
    (fun i j z hz ↦ by
      change Point.evaluate (a.left ⁻¹ᵁ _) (a.left.app _ _) (u.cover z) * T z i = T z j
      rw [← Point.evaluate_map a]
      exact (hChart i z hz).2 j)
  exact ⟨hasCocycleCoordinatesOfIso ((analytifyModules Y).mapIso
    ((Scheme.Modules.pullbackComp f.left (retainedCubicImmersion (b := m) w)).app
      (ProjSpace.twistingSheaf ℂ c.n))) coord⟩

private theorem pullbackDualCoordinates {Y : Over CSpec} [IsIntegral Y.left]
    [Smooth Y.hom] [IsProjective Y.hom] (u : MarkedUniformization Y)
    {Z : Scheme} (f : Y.left ⟶ Z) {L : Z.Modules} (hL : Scheme.Modules.IsInvertible L)
    {e : (Fin u.rank → ℤ) → b5_V (Fin u.rank → ℤ) u.filtration → ℂ}
    (he : ∀ l, Differentiable ℂ (e l)) (he0 : ∀ l z, e l z ≠ 0)
    (h : HasCocycleCoordinates Y ((Scheme.Modules.pullback f).obj L) u e) :
    Nonempty (HasCocycleCoordinates Y ((Scheme.Modules.pullback f).obj (Scheme.Modules.dual L)) u
      (fun l z ↦ (e l z)⁻¹)) := by
  have hD := (Scheme.Modules.IsInvertible.dual_monoidalV2 hL).1
  obtain ⟨d⟩ := (Scheme.Modules.IsInvertible.dual_monoidalV2 hL).2
  obtain ⟨t⟩ := nonempty_analytify_tensor_iso (X := Y) (hL.pullback f) (hD.pullback f)
  let p : ((Scheme.Modules.pullback f).obj L ⊗
      (Scheme.Modules.pullback f).obj (Scheme.Modules.dual L)) ≅ 𝟙_ Y.left.Modules :=
    (Scheme.Modules.pullbackTensorObjIso f _ _).symm ≪≫
      (Scheme.Modules.pullback f).mapIso d ≪≫ Scheme.Modules.pullbackUnitIso f
  exact hasCocycleCoordinates_of_analyticTensor_unit u (hL.pullback f) (hD.pullback f)
    (t.symm ≪≫ (analytifyModules Y).mapIso p) he he0 h

private theorem pullbackMumfordCoordinates {g d n : ℕ}
    (A : PolarisedAbelianScheme g d n ℂ) {Y : Over CSpec} [IsIntegral Y.left]
    [Smooth Y.hom] [IsProjective Y.hom] (u : MarkedUniformization Y)
    (f : Y.left ⟶ pullback A.f A.f)
    {eAdd eFirst eSecond : (Fin u.rank → ℤ) → b5_V (Fin u.rank → ℤ) u.filtration → ℂ}
    (hAdd : HasCocycleCoordinates Y
      ((Scheme.Modules.pullback (f ≫ Polarisation.addMor A.f A.L)).obj A.pol) u eAdd)
    (hFirst : HasCocycleCoordinates Y
      ((Scheme.Modules.pullback (f ≫ pullback.fst A.f A.f)).obj A.pol) u eFirst)
    (hSecond : HasCocycleCoordinates Y
      ((Scheme.Modules.pullback (f ≫ pullback.snd A.f A.f)).obj A.pol) u eSecond)
    (hda : ∀ l, Differentiable ℂ (eAdd l)) (hza : ∀ l z, eAdd l z ≠ 0)
    (hdf : ∀ l, Differentiable ℂ (eFirst l)) (hzf : ∀ l z, eFirst l z ≠ 0)
    (hds : ∀ l, Differentiable ℂ (eSecond l)) (hzs : ∀ l z, eSecond l z ≠ 0) :
    Nonempty (HasCocycleCoordinates Y
      ((Scheme.Modules.pullback f).obj (Polarisation.mumfordBundle A.f A.L A.pol)) u
      (fun l z ↦ eAdd l z * ((eFirst l z)⁻¹ * (eSecond l z)⁻¹))) := by
  let add := Polarisation.addMor A.f A.L
  let fst := pullback.fst A.f A.f
  let snd := pullback.snd A.f A.f
  let D := Scheme.Modules.dual A.pol
  let M := (Scheme.Modules.pullback (f ≫ add)).obj A.pol
  let P := (Scheme.Modules.pullback (f ≫ fst)).obj D
  let Q := (Scheme.Modules.pullback (f ≫ snd)).obj D
  have hM : Scheme.Modules.IsInvertible M := A.pol_isInvertible.pullback _
  have hD : Scheme.Modules.IsInvertible D :=
    (Scheme.Modules.IsInvertible.dual_monoidalV2 A.pol_isInvertible).1
  have hP : Scheme.Modules.IsInvertible P := hD.pullback _
  have hQ : Scheme.Modules.IsInvertible Q := hD.pullback _
  obtain ⟨cP⟩ := pullbackDualCoordinates u (f ≫ fst) A.pol_isInvertible hdf hzf hFirst
  obtain ⟨cQ⟩ := pullbackDualCoordinates u (f ≫ snd) A.pol_isInvertible hds hzs hSecond
  obtain ⟨p⟩ := nonempty_analytify_tensor_iso (X := Y) hP hQ
  have hp (l) : Differentiable ℂ (fun z ↦ (eFirst l z)⁻¹) := (hdf l).inv (hzf l)
  have hq (l) : Differentiable ℂ (fun z ↦ (eSecond l z)⁻¹) := (hds l).inv (hzs l)
  obtain ⟨cPQ⟩ := hasCocycleCoordinates_of_analyticTensor u hP hQ p
    hp (fun l z ↦ inv_ne_zero (hzf l z)) hq (fun l z ↦ inv_ne_zero (hzs l z)) cP cQ
  obtain ⟨t⟩ := nonempty_analytify_tensor_iso (X := Y) hM (hP.tensor hQ)
  obtain ⟨c⟩ := hasCocycleCoordinates_of_analyticTensor u hM (hP.tensor hQ) t hda hza
    (fun l ↦ (hp l).mul (hq l))
    (fun l z ↦ mul_ne_zero (inv_ne_zero (hzf l z)) (inv_ne_zero (hzs l z))) hAdd cPQ
  let j : (Scheme.Modules.pullback f).obj (Polarisation.mumfordBundle A.f A.L A.pol) ≅
      M ⊗ (P ⊗ Q) :=
    Scheme.Modules.pullbackTensorObjIso f _ _ ≪≫
      whiskerLeftIso _ (Scheme.Modules.pullbackTensorObjIso f _ _) ≪≫
      ((Scheme.Modules.pullbackComp f add).app A.pol ⊗ᵢ
        ((Scheme.Modules.pullbackComp f fst).app D ⊗ᵢ (Scheme.Modules.pullbackComp f snd).app D))
  exact ⟨hasCocycleCoordinatesOfIso ((analytifyModules Y).mapIso j) c⟩

end RosatiCoordinates

section RosatiProduct

open MonoidalCategory HodgeLean.Foundations.LefschetzOneOne
open HodgeLean.Foundations.Library.Families.ThetaAmpleComparison
open HodgeLean.Foundations.Library.Families.WeilAnalyticGeneratorFieldInputsProofs
open scoped CategoryTheory.MonObj

local notation "Λ" => weil_period_Lattice (Fin 4 ⊕ Fin 4)

private theorem graphAddPoint {m : wtr_Domain 4} {Y : Over CSpec} (p : ComplexPoint Y)
    (f g : Y ⟶ X[m]) :
    Point.map (f * g) p = Point.map f p * Point.map g p :=
  MonObj.comp_mul p f g

private def graphSignedRoot (m : wtr_Domain 4) (b : Bool) : Cover →ₗ[ℂ] Cover :=
  if b then graphQuotientCoordinates m ∘ₗ
    b2_cplxMap weil_period_omega.toAddMonoidHom ∘ₗ graphQuotientLift else
    -(graphQuotientCoordinates m ∘ₗ
      b2_cplxMap weil_period_omega.toAddMonoidHom ∘ₗ graphQuotientLift)

private def graphSignedPeriod (b : Bool) (l : Λ) : Λ :=
  if b then weil_period_omega l else -weil_period_omega l

private theorem graphSignedRoot_period (m : wtr_Domain 4) (b : Bool) (l : Λ) :
    graphSignedRoot m b (graphPeriodShift m l) = graphPeriodShift m (graphSignedPeriod b l) := by
  have h := periodShift_root m l
  cases b
  · change -jointGraphRootLift m (graphPeriodShift m l) = graphPeriodShift m (-weil_period_omega l)
    change _ = graphQuotientCoordinates m (b2_incl Λ (-weil_period_omega l))
    rw [map_neg, map_neg, ← h]
    rfl
  · exact h.symm

private theorem graphSignedGenerator_point {n : ℕ} (m : wtr_Domain 4)
    (hLevel : IsLevelBasis (relativeGroupLawOfGrpObj ℂ X[m].hom) 8 n (jointGraphLevel m n))
    (hCubic : JointGraphCubicProperties m) (a : X[m] ⟶ X[m])
    (ha : ∀ v, Point.map a (jointGraphPoint m v) = jointGraphPoint m (jointGraphRootLift m v))
    (b : Bool) (v : Cover) :
    Point.map (signedGenerator (jointGraphPolarisedFibre m n hLevel hCubic) a b)
      (jointGraphPoint m v) = jointGraphPoint m (graphSignedRoot m b v) := by
  cases b
  · let X := jointGraphPolarisedFibre m n hLevel hCubic
    let neg : X[m] ⟶ X[m] :=
      Over.homMk (Polarisation.negMor X.f X.L) (Polarisation.negMor_over X.f X.L)
    have hInv : neg = (𝟙 X[m])⁻¹ := by
      apply Over.OverMorphism.ext
      rfl
    change Point.map (a ≫ neg) (jointGraphPoint m v) =
      jointGraphPoint m (-jointGraphRootLift m v)
    rw [hInv, Point.map_comp_apply, ha, jointGraphPoint_neg]
    change jointGraphPoint m (jointGraphRootLift m v) ≫ (𝟙 X[m])⁻¹ = _
    rw [GrpObj.comp_inv, Category.comp_id]
  · exact ha v

private theorem graphMumfordCoordinates {Y : Over CSpec} [IsIntegral Y.left]
    [Smooth Y.hom] [IsProjective Y.hom] (u : MarkedUniformization Y) {n : ℕ} (m : wtr_Domain 4)
    (hLevel : IsLevelBasis (relativeGroupLawOfGrpObj ℂ X[m].hom) 8 n (jointGraphLevel m n))
    (hCubic : JointGraphCubicProperties m)
    (f g : Y ⟶ X[m])
    (s t : b5_V (Fin u.rank → ℤ) u.filtration →ₗ[ℂ] Cover)
    (l k : (Fin u.rank → ℤ) → Λ)
    (hs : ∀ z, Point.map f (u.cover z) = jointGraphPoint m (s z))
    (ht : ∀ z, Point.map g (u.cover z) = jointGraphPoint m (t z))
    (hl : ∀ a, s (b5_lattice _ u.filtration a) = graphPeriodShift m (l a))
    (hk : ∀ a, t (b5_lattice _ u.filtration a) = graphPeriodShift m (k a)) :
    let X := jointGraphPolarisedFibre m n hLevel hCubic
    let p := pullback.lift f.left g.left ((Over.w f).trans (Over.w g).symm)
    Nonempty (HasCocycleCoordinates Y
      ((Scheme.Modules.pullback p).obj (Polarisation.mumfordBundle X.f X.L X.pol)) u
      (fun a z ↦ normalizedMumfordFactor m (l a) (k a) (s z) (t z))) := by
  let X := jointGraphPolarisedFibre m n hLevel hCubic
  let p := pullback.lift f.left g.left ((Over.w f).trans (Over.w g).symm)
  have hAdd : p ≫ Polarisation.addMor X.f X.L = (f * g).left := by
    change p ≫ ((CartesianMonoidalCategory.fst X[m] X[m]) *
      (CartesianMonoidalCategory.snd X[m] X[m])).left = _
    let pOver := CartesianMonoidalCategory.lift f g
    change (pOver ≫ (CartesianMonoidalCategory.fst X[m] X[m] *
      CartesianMonoidalCategory.snd X[m] X[m])).left = _
    rw [MonObj.comp_mul, CartesianMonoidalCategory.lift_fst, CartesianMonoidalCategory.lift_snd]
  have hadd z : Point.map (f * g) (u.cover z) = jointGraphPoint m ((s + t) z) := by
    rw [graphAddPoint, hs, ht, LinearMap.add_apply, jointGraphPoint_add]
  have hperiod a : (s + t) (b5_lattice _ u.filtration a) = graphPeriodShift m (l a + k a) := by
    simp only [LinearMap.add_apply, hl, hk, graphPeriodShift, map_add]
  obtain ⟨cAdd⟩ := graphCubicPullbackCoordinates u m (f * g) (s + t) (fun a ↦ l a + k a) hadd hperiod
  obtain ⟨cFirst⟩ := graphCubicPullbackCoordinates u m f s l hs hl
  obtain ⟨cSecond⟩ := graphCubicPullbackCoordinates u m g t k ht hk
  have hd (a : Λ) (v : b5_V (Fin u.rank → ℤ) u.filtration →ₗ[ℂ] Cover) :
      Differentiable ℂ (fun z ↦ graphPolarizationFactor m a (v z) ^ 3) := by
    unfold graphPolarizationFactor
    let B : Cover →ₗ[ℂ] ℂ :=
      ((weil_period_E (weil_period_diag 3 1)).baseChange ℂ (b2_incl Λ a)).comp graphQuotientLift
    have hB := B.toContinuousLinearMap.differentiable.comp
      (v.toContinuousLinearMap.differentiable.add_const ((2 : ℂ)⁻¹ • graphPeriodShift m a))
    exact (((hB.const_mul (2 * Real.pi * Complex.I)).cexp).const_mul _).pow 3
  have h0 (a : Λ) (z : Cover) : graphPolarizationFactor m a z ^ 3 ≠ 0 :=
    pow_ne_zero _ (mul_ne_zero (b5_chi Λ _ a).coe_ne_zero (Complex.exp_ne_zero _))
  have hFirst : p ≫ pullback.fst X.f X.f = f.left := pullback.lift_fst _ _ _
  have hSecond : p ≫ pullback.snd X.f X.f = g.left := pullback.lift_snd _ _ _
  have hA : HasCocycleCoordinates Y
      ((Scheme.Modules.pullback (p ≫ Polarisation.addMor X.f X.L)).obj X.pol)
      u (fun a z ↦ graphPolarizationFactor m (l a + k a) ((s + t) z) ^ 3) := by
    rw [hAdd]
    exact cAdd
  have hF : HasCocycleCoordinates Y ((Scheme.Modules.pullback (p ≫ pullback.fst X.f X.f)).obj X.pol)
      u (fun a z ↦ graphPolarizationFactor m (l a) (s z) ^ 3) := by
    rw [hFirst]
    exact cFirst
  have hS : HasCocycleCoordinates Y ((Scheme.Modules.pullback (p ≫ pullback.snd X.f X.f)).obj X.pol)
      u (fun a z ↦ graphPolarizationFactor m (k a) (t z) ^ 3) := by
    rw [hSecond]
    exact cSecond
  obtain ⟨c⟩ := pullbackMumfordCoordinates X u p hA hF hS
    (fun a ↦ hd (l a + k a) (s + t)) (fun a z ↦ h0 (l a + k a) ((s + t) z))
    (fun a ↦ hd (l a) s) (fun a z ↦ h0 (l a) (s z))
    (fun a ↦ hd (k a) t) (fun a z ↦ h0 (k a) (t z))
  have he : (fun a z ↦ normalizedMumfordFactor m (l a) (k a) (s z) (t z)) =
      (fun a z ↦ graphPolarizationFactor m (l a + k a) ((s + t) z) ^ 3 *
        ((graphPolarizationFactor m (l a) (s z) ^ 3)⁻¹ *
          (graphPolarizationFactor m (k a) (t z) ^ 3)⁻¹)) := by
    funext a z
    rw [LinearMap.add_apply]
    exact cube_div_product (graphPolarizationFactor m (l a + k a) (s z + t z))
      (graphPolarizationFactor m (l a) (s z)) (graphPolarizationFactor m (k a) (t z))
  change Nonempty (HasCocycleCoordinates Y
    ((Scheme.Modules.pullback p).obj (Polarisation.mumfordBundle X.f X.L X.pol)) u
    (fun a z ↦ normalizedMumfordFactor m (l a) (k a) (s z) (t z)))
  rw [he]
  exact ⟨c⟩

theorem jointGraph_analyticGeneratorRosati_aux
    {n : ℕ} (m : wtr_Domain 4)
    (hLevel : IsLevelBasis (relativeGroupLawOfGrpObj ℂ X[m].hom) 8 n (jointGraphLevel m n))
    (hCubic : JointGraphCubicProperties m) (a : X[m] ⟶ X[m])
    (ha : ∀ v, Point.map a (jointGraphPoint m v) = jointGraphPoint m (jointGraphRootLift m v)) :
    let X := jointGraphPolarisedFibre m n hLevel hCubic
    ∀ positive : Bool, Nonempty (AnalyticLineComparison (Over.mk (pullback.fst X.f X.f ≫ X.f))
      (rosatiSecondLine X (signedGenerator X a positive))
      (rosatiFirstLine X (signedGenerator X a (!positive)))) := by
  let X := jointGraphPolarisedFibre m n hLevel hCubic
  let Y : Over CSpec := X[m] ⊗ X[m]
  let fst : Y ⟶ X[m] := CartesianMonoidalCategory.fst X[m] X[m]
  let snd : Y ⟶ X[m] := CartesianMonoidalCategory.snd X[m] X[m]
  letI : IsMonHom fst := inferInstanceAs (IsMonHom (CartesianMonoidalCategory.fst X[m] X[m]))
  letI : IsMonHom snd := inferInstanceAs (IsMonHom (CartesianMonoidalCategory.snd X[m] X[m]))
  letI : IsIntegral X.A := inferInstanceAs (IsIntegral X[m].left)
  letI : Smooth X.f := X.bundle.smooth
  letI : IsProjective X.f := inferInstanceAs (IsProjective X[m].hom)
  letI : IsIntegral Y.left := isIntegral_pullback_of_isAlgClosed ℂ _ _ X.f X.f
  letI : Smooth Y.hom := inferInstanceAs (Smooth (pullback.fst X.f X.f ≫ X.f))
  letI : IsProjective Y.hom := spec_g3c_isProjective_pullback X.f X.f
  let u := markedUniformization Y
  obtain ⟨s, l, hs, hl⟩ := markedGraphLift m fst
  obtain ⟨t, k, ht, hk⟩ := markedGraphLift m snd
  change ∀ b : Bool, Nonempty (AnalyticLineComparison Y
    (rosatiSecondLine X (signedGenerator X a b)) (rosatiFirstLine X (signedGenerator X a (!b))))
  intro b
  let a₂ : X[m] ⟶ X[m] := signedGenerator X a b
  let a₁ : X[m] ⟶ X[m] := signedGenerator X a (!b)
  let r₂ := graphSignedRoot m b
  let r₁ := graphSignedRoot m (!b)
  obtain ⟨c₂⟩ := graphMumfordCoordinates u m hLevel hCubic fst (snd ≫ a₂) s (r₂ ∘ₗ t) l
    (graphSignedPeriod b ∘ k) hs
    (fun z ↦ (Point.map_comp_apply snd a₂ (u.cover z)).trans
      ((congrArg (Point.map a₂) (ht z)).trans (graphSignedGenerator_point m hLevel hCubic a ha b (t z))))
    hl (fun a ↦ by rw [LinearMap.comp_apply, hk]; exact graphSignedRoot_period m b (k a))
  obtain ⟨c₁⟩ := graphMumfordCoordinates u m hLevel hCubic (fst ≫ a₁) snd (r₁ ∘ₗ s) t
    (graphSignedPeriod (!b) ∘ l) k
    (fun z ↦ (Point.map_comp_apply fst a₁ (u.cover z)).trans
      ((congrArg (Point.map a₁) (hs z)).trans (graphSignedGenerator_point m hLevel hCubic a ha (!b) (s z))))
    ht (fun a ↦ by rw [LinearMap.comp_apply, hl]; exact graphSignedRoot_period m (!b) (l a)) hk
  have hFactor (a) (z) :
      normalizedMumfordFactor m (l a) (graphSignedPeriod b (k a)) (s z) (r₂ (t z)) =
        normalizedMumfordFactor m (graphSignedPeriod (!b) (l a)) (k a) (r₁ (s z)) (t z) := by
    cases b
    · exact normalizedMumfordFactor_root_opposite m (l a) (k a) (s z) (t z)
    · exact normalizedMumfordFactor_root m (l a) (k a) (s z) (t z)
  let M := rosatiSecondLine X a₂
  let N := rosatiFirstLine X a₁
  let e (a) (z) := normalizedMumfordFactor m (l a) (graphSignedPeriod b (k a)) (s z) (r₂ (t z))
  have hM : HasCocycleCoordinates Y M u e := c₂
  have hN : HasCocycleCoordinates Y N u e := by
    have he : e = fun a z ↦
        normalizedMumfordFactor m (graphSignedPeriod (!b) (l a)) (k a) (r₁ (s z)) (t z) :=
      funext (fun a ↦ funext (hFactor a))
    rw [he]
    exact c₁
  let p₂ := pullback.lift fst.left (snd ≫ a₂).left ((Over.w fst).trans (Over.w (snd ≫ a₂)).symm)
  let p₁ := pullback.lift (fst ≫ a₁).left snd.left ((Over.w (fst ≫ a₁)).trans (Over.w snd).symm)
  exact ⟨{ source := mumfordPullbackLine X p₂
           target := mumfordPullbackLine X p₁
           source_eq := rfl
           target_eq := rfl
           iso := analyticLineIsoOfCocycleCoordinates hM hN }⟩

end RosatiProduct

private theorem markedFibres_of_installedGraphOrder
    {n : ℕ}
    (hLevel : ∀ m, IsLevelBasis (relativeGroupLawOfGrpObj ℂ X[m].hom) 8 n (jointGraphLevel m n))
    (hZero : ∀ m, ((relativeGroupLawOfGrpObj ℂ X[m].hom).one (𝟙 CSpec)).1 =
      (jointGraphPoint m 0).left)
    (hCubic : ∀ m, JointGraphCubicProperties m)
    (hOrder : ∀ m, ∃ w : Library.Families.WeilModuli.WeilStructure (QuadraticAlgebra ℤ (-3) 0) star 4
        (jointGraphPolarisedFibre m n (hLevel m) (hCubic m)),
      CupProductOfNatural.sheafPullbackLinear (TopCat.ofHom (Point.continuousMap (generator w))) 1 =
        (boundary_g34_universalFamily.univ m).W.J) : Nonempty (MarkedFibres n) := by
  let fibre (m : wtr_Domain 4) := jointGraphPolarisedFibre m n (hLevel m) (hCubic m)
  let graphIso (m : wtr_Domain 4) (P : PolarisedAbelianScheme 8 (g34N + 1) n ℂ)
      (hP : P = fibre m) : Over.mk P.f ≅ X[m] :=
    eqToIso (congrArg (fun Q : PolarisedAbelianScheme 8 (g34N + 1) n ℂ ↦ Over.mk Q.f) hP)
  have marking (m : wtr_Domain 4) (P : PolarisedAbelianScheme 8 (g34N + 1) n ℂ)
      (hP : P = fibre m) :
      let δ := graphIso m P hP
      (P.L.one (𝟙 CSpec)).1 ≫ δ.hom.left = (jointGraphPoint m 0).left ∧
      (∀ i : Fin (2 * 8), (P.P i).1 ≫ δ.hom.left =
        (jointGraphPoint m (retainedCubicMarkLift n m i.succ)).left) ∧
      Nonempty (((Scheme.Modules.pullback δ.inv.left).obj P.pol) ≅ jointGraphCubicLine m) ∧
      ∃ w : Library.Families.WeilModuli.WeilStructure (QuadraticAlgebra ℤ (-3) 0) star 4 P,
        CupProductOfNatural.sheafPullbackLinear
          (TopCat.ofHom (Point.continuousMap (δ.inv ≫ generator w ≫ δ.hom))) 1 =
          (boundary_g34_universalFamily.univ m).W.J := by
    subst P
    simp only [graphIso]
    exact ⟨hZero m, fun _ ↦ rfl, ⟨(Scheme.Modules.pullbackId X[m].left).app _⟩, hOrder m⟩
  choose obj hObj hAdapted using fun m : wtr_Domain 4 ↦
    jointGraph_exists_adaptedFrame_aux m (hLevel m) (hCubic m)
  have marked (m : wtr_Domain 4) := marking m (obj m).toPolarisedAbelianScheme (hObj m)
  choose w hw using fun m : wtr_Domain 4 ↦ (marked m).2.2.2
  exact ⟨{
    obj := obj
    adapted := hAdapted
    objIso := fun m ↦ graphIso m (obj m).toPolarisedAbelianScheme (hObj m)
    zero := fun m ↦ (marked m).1
    level := fun m ↦ (marked m).2.1
    cubic := fun m ↦ (marked m).2.2.1
    w := w
    generator := hw }⟩

theorem exists_nativeJointMarkedFibres_aux
    {n : ℕ} (hn : 3 ≤ n)
    (hSymm : ∀ (m : wtr_Domain 4)
      (hLevel : IsLevelBasis (relativeGroupLawOfGrpObj ℂ X[m].hom) 8 n (jointGraphLevel m n))
      (hCubic : JointGraphCubicProperties m),
      let X := jointGraphPolarisedFibre m n hLevel hCubic
      Nonempty (((Scheme.Modules.pullback (Polarisation.negMor X.f X.L)).obj X.pol) ≅ X.pol))
    (hRosati : ∀ (m : wtr_Domain 4)
      (hLevel : IsLevelBasis (relativeGroupLawOfGrpObj ℂ X[m].hom) 8 n (jointGraphLevel m n))
      (hCubic : JointGraphCubicProperties m) (a : X[m] ⟶ X[m]),
      (∀ v, Point.map a (jointGraphPoint m v) = jointGraphPoint m (jointGraphRootLift m v)) →
      let X := jointGraphPolarisedFibre m n hLevel hCubic
      ∀ b : Bool, Nonempty (rosatiSecondLine X (signedGenerator X a b) ≅
        rosatiFirstLine X (signedGenerator X a (!b)))) : Nonempty (MarkedFibres n) := by
  let hLevel (m : wtr_Domain 4) := (jointGraphLevel_isBasis_aux hn m).2
  let hCubic (m : wtr_Domain 4) := jointGraphCubic_properties_aux m
  apply markedFibres_of_installedGraphOrder hLevel (fun m ↦ (jointGraphLevel_isBasis_aux hn m).1) hCubic
  intro m
  let X := jointGraphPolarisedFibre m n (hLevel m) (hCubic m)
  obtain ⟨a, A, hLift, hCoh, hMul, hSquare, hExp, hTrace⟩ :=
    jointGraph_exists_nativeGenerator_aux m (hLevel m) (hCubic m)
  have hDim : TopologicalSpace.dim (Over.mk X.f).left = 2 * 4 := by
    change TopologicalSpace.dim X[m].left = 2 * 4
    rw [boundary_g34_universalFamily_fibres]
    exact weil_period_fibre_dimension 3 1 (by norm_num) m
  have hSymmetric : Polarisation.IsSymmetric X.f X.L X.pol :=
    (Polarisation.locIsoOnBase_iff_nonempty_iso_of_field X.f _ _).2 (hSymm m (hLevel m) (hCubic m))
  have hRosatiCompatible : GeneratorRosati X a := by
    intro positive
    exact (Polarisation.locIsoOnBase_iff_nonempty_iso_of_field (pullback.fst X.f X.f ≫ X.f)
      (rosatiSecondLine X (signedGenerator X a positive))
      (rosatiFirstLine X (signedGenerator X a (!positive)))).2
      (hRosati m (hLevel m) (hCubic m) a hLift positive)
  obtain ⟨w, hw⟩ :=
    Library.Families.WeilOrderInstallation.exists_weilStructure_of_generatorRosati (sig := 4)
      X a hMul hSquare A hExp hTrace hDim hSymmetric hRosatiCompatible
  let pullH1 (u : X[m] ⟶ X[m]) :=
    CupProductOfNatural.sheafPullbackLinear (TopCat.ofHom (Point.continuousMap u)) 1
  exact ⟨w, (congrArg pullH1 hw).trans hCoh⟩

end G34NativeJointProofs

end HodgeLean.Foundations.Program.G34Native.G34RetainedCubic
