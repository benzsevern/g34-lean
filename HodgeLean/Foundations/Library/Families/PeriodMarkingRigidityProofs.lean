module

public import HodgeLean.Adapters.LatticeClassHQDefs
public import HodgeLean.Foundations.Program.G34Native.Assembly.G34PaperHmwcDefs
import HodgeLean.Foundations.Library.Families.ProjSpaceMapComp
import HodgeLean.Foundations.Library.Families.SatisfyingFineModuliUnique
import HodgeLean.Foundations.Library.Families.SatisfyingGluedFamilyFibre
import HodgeLean.Foundations.Library.Hilbert.ComplexPointsPullback
import HodgeLean.Foundations.Program.G34Native.Assembly.G34CTrimNativeWitness
import HodgeLean.Foundations.Program.G34Native.Assembly.G34CTrimOrdinaryChart
import HodgeLean.Foundations.Program.G34Native.Assembly.G34NativeWitnessUnits
import HodgeLean.Foundations.Program.G34Native.Assembly.G34PaperHmwcContinuitySteps
import HodgeLean.Ported.FLT.Theorems.Thm_AlgebraicGeometry_PolarisedAbelianScheme_exists_isPullback_univ
import HodgeLean.Ported.FLT.Theorems.Thm_AlgebraicGeometry_PolarisedAbelianScheme_thetaTypeLocally_of_isPullback
import Mathlib.Topology.Connected.LocallyPathConnected

/-! # Proofs for integral period marking rigidity -/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory HodgeLean.Adapters HodgeLean.RealDefs
open HodgeLean.Foundations.CupProductOfNatural
  (cupComparison_sheafPullback sheafPullbackLinear_apply)
open HodgeLean.Foundations.Library.Hilbert.FlatFamilyFibreClassProps (homeoHom)
open HodgeLean.Topology.RationalSheafComparison (sheafPullback sheafPullback_comp sheafPullback_id)

namespace HodgeLean.Foundations.Library.Families.PeriodMarkingRigidity

/-- In the reference fibre, a path in a small path-connected base neighbourhood gives a homotopy of
the marked loops. Apply loop-period homotopy invariance after naturality. Source: Voisin, *Hodge
Theory and Complex Algebraic Geometry I* (2002), §9.1 (citation not checked against the text);
`loopPeriod_eq_of_homotopy` and `loopPeriod_comp`. -/
theorem isLocallyConstant_transportedPeriod_aux
    {B : Type} [TopologicalSpace B] [LocallyPathConnectedSpace B]
    (X : B → Over (Spec (CommRingCat.of ℂ)))
    [∀ b, GrpObj (X b)] [∀ b, IsIntegral (X b).left]
    [∀ b, Smooth (X b).hom] [∀ b, IsProjective (X b).hom]
    (origin : B) (τ : ∀ b, ComplexPoint (X origin) ≃ₜ ComplexPoint (X b))
    (v : ∀ b, abelianPeriodLattice (X b))
    (hloop : Continuous (fun z : B × UnitAddCircle ↦ (τ z.1).symm
      (abelianLatticeLoop (X z.1) (v z.1) z.2)))
    (x : HQ (X origin) 1) :
    IsLocallyConstant (fun b ↦ abelianPeriodEquiv (X b)
      (sheafPullback (homeoHom (τ b).symm) 1 x) (v b)) := by
  let referenceLoop (b : B) : C(UnitAddCircle, ComplexPoint (X origin)) :=
    ContinuousMap.comp ⟨(τ b).symm, (τ b).symm.continuous⟩ (abelianLatticeLoop (X b) (v b))
  let referenceClass := cupComparison (X origin) 1 x
  have period_eq (b : B) :
      abelianPeriodEquiv (X b) (sheafPullback (homeoHom (τ b).symm) 1 x) (v b) =
        loopPeriod (referenceLoop b) referenceClass := by
    let f : C(ComplexPoint (X b), ComplexPoint (X origin)) :=
      ⟨(τ b).symm, (τ b).symm.continuous⟩
    let y : HQ (X b) 1 := sheafPullback (homeoHom (τ b).symm) 1 x
    let p := abelianLatticeLoop (X b) (v b)
    have hcompare : cupComparison (X b) 1 y =
        AlgebraicTopology.Singular.cohomologyMap ℚ 1 (TopCat.ofHom f) referenceClass :=
      (congrArg (fun w : HQ (X b) 1 ↦ cupComparison (X b) 1 w)
        (sheafPullbackLinear_apply (homeoHom (τ b).symm) 1 x).symm).trans
        (cupComparison_sheafPullback (X b) (homeoHom (τ b).symm) 1 x)
    calc
      abelianPeriodEquiv (X b) y (v b) = abelianPeriod (X b) y (v b) :=
        Classical.choose_spec (spec_abelianPeriod_equiv (X b)) y (v b)
      _ = loopPeriod p (cupComparison (X b) 1 y) := rfl
      _ = loopPeriod (referenceLoop b) referenceClass :=
        (congrArg (fun w ↦ loopPeriod p w) hcompare).trans
          (loopPeriod_comp f p referenceClass).symm
  refine (IsLocallyConstant.iff_eventually_eq _).2 fun b ↦ ?_
  obtain ⟨U, ⟨hU, hpath⟩⟩ := (path_connected_basis b).ex_mem
  filter_upwards [hU] with c hc
  let path : Path c b := (hpath.joinedIn c hc b (mem_of_mem_nhds hU)).somePath
  let evaluate (d : B) (z : UnitAddCircle) :=
    (τ d).symm (abelianLatticeLoop (X d) (v d) z)
  let H : ContinuousMap.Homotopy (referenceLoop c) (referenceLoop b) :=
    ⟨⟨fun z ↦ evaluate (path z.1) z.2,
        hloop.comp ((path.continuous.comp continuous_fst).prodMk continuous_snd)⟩,
      fun z ↦ congrArg (fun d ↦ evaluate d z) path.source,
      fun z ↦ congrArg (fun d ↦ evaluate d z) path.target⟩
  change abelianPeriodEquiv (X c) (sheafPullback (homeoHom (τ c).symm) 1 x) (v c) =
    abelianPeriodEquiv (X b) (sheafPullback (homeoHom (τ b).symm) 1 x) (v b)
  rw [period_eq c, period_eq b]
  exact DFunLike.congr_fun (loopPeriod_eq_of_homotopy H) referenceClass

section G34

open HodgeLean.Papers HodgeLean.Foundations.Program
open HodgeLean.Foundations.Program.G34Native
open HodgeLean.Foundations.Program.G34Native.G34PaperHmwc
open HodgeLean.Foundations.Analytic (an_manifoldSpace anb_isHolFun_continuous)
open HodgeLean.Foundations.Library.Hilbert.EmbeddedFramedLocus (coefficientSpec coefficientSpecMap)
open G34CTrimAffineClassifiersProofs (coefficientSpecMap_comp_hom)
open G34CTrimClassifyingChartProofs (continuous_affineSpecEquiv_symm_comp)
open G34PaperModuli (objPair)
open G34PaperModuliA2W (g34Delta g34N)

local notation "F" => boundary_g34_universalFamily
local macro "FixedMarkings" : term =>
  `(weilPeriodIntegralMarking 3 1 (by norm_num) (F).univ boundary_g34_universalFamily_fibres)

/-- Use the C-trim charts of the marked fibres and change fine moduli presentations by the
isomorphism respecting the classifying point of each test object.
Source: Severn, G34 v1.5, §2.1 `subsec:moduli`, TeX 149–151 (checked against source). -/
theorem continuous_ordinaryClassifyingMap_of_markedFibres_aux
    {n : ℕ} (M : OrdinaryModel n) (D : MarkedFibres n) (hn : 3 ≤ n) :
    Continuous (G34PDBridge.paperClassifyingMap M.pt D.obj D.thetaType) := by
  refine continuous_iff_continuousAt.2 fun b ↦ ?_
  obtain ⟨W⟩ := cTrimNativeWitness_nonempty hn D b
  obtain ⟨C⟩ := cTrimClassifyingChart_of_nativeWitness hn W
  let f : coefficientSpec C.B ⟶ Over.mk M.πM :=
    Over.homMk (M.pt C.B (coefficientSpec C.B).hom C.u).1
      (M.pt C.B (coefficientSpec C.B).hom C.u).2
  have hChart (w : C.U) : G34PDBridge.paperClassifyingMap M.pt D.obj D.thetaType w.1 =
      Point.map f ((ComplexPoint.affineSpecEquiv C.B).symm (C.q w)) := by
    let φ := (C.q w).toRingHom
    obtain ⟨u, hpb⟩ := PolarisedAbelianScheme.exists_isPullback_univ φ C.u.val
    let X : PolarisedAbelianScheme.Satisfying 8 (g34N + 1) n
        (PolarisedAbelianScheme.ThetaTypeLocally g34Delta) ℂ :=
      ⟨u, PolarisedAbelianScheme.thetaTypeLocally_of_isPullback g34Delta φ _ _ hpb C.u.prop⟩
    let M₀ := g34ChosenOrdinaryModel n C.hn
    let h₀ := g34ChosenOrdinaryModel_isFineModuli n C.hn
    let Y := (objPair D.obj D.thetaType D.w w.1).1
    have hBase : Spec.map (CommRingCat.ofHom φ) ≫ (coefficientSpec C.B).hom = 𝟙 _ :=
      coefficientSpecMap_comp_hom (C.q w)
    have hEq : (M₀.pt ℂ (𝟙 _) Y).1 = (M₀.pt ℂ (𝟙 _) X).1 :=
      (C.ordinary w).trans (h₀.pt_pullback C.B ℂ φ _ _ hBase C.u X hpb).symm
    exact Over.OverMorphism.ext ((h₀.pt_eq_of_pt_eq M.fine ℂ (𝟙 _) Y X hEq).trans
      (M.fine.pt_pullback C.B ℂ φ _ _ hBase C.u X hpb))
  have hCont : ContinuousOn (G34PDBridge.paperClassifyingMap M.pt D.obj D.thetaType) C.U := by
    apply continuousOn_iff_continuous_domRestrict.2
    change Continuous (fun w : C.U ↦ G34PDBridge.paperClassifyingMap M.pt D.obj D.thetaType w.1)
    rw [funext hChart]
    exact (Point.continuous_map f).comp (continuous_affineSpecEquiv_symm_comp C.q fun r ↦
      anb_isHolFun_continuous (an_manifoldSpace (Fin (4 ^ 2) → ℂ) (wtr_Domain 4)).atlas
        (C.holomorphic r))
  exact hCont.continuousAt (C.U.isOpen.mem_nhds C.mem)

open CategoryTheory.Limits
open HodgeLean.Foundations.Program
open HodgeLean.Foundations.Library.Families.SatisfyingUniversalFamily
open HodgeLean.Foundations.Library.Hilbert (degreeProjectiveSpace)
open HodgeLean.Foundations.Library.Hilbert.ComplexPointsPullback
open HodgeLean.Foundations.Library.Hilbert.EmbeddedFramedLocus.CTrimJointMap
open BoundaryPeriodTorus G34CTrimAffineClassifiersProofs G34CTrimOrdinaryChartProofs
open G34RetainedCubic

local notation "CS" => Spec (CommRingCat.of ℂ)
local notation "PAS" => PolarisedAbelianScheme.Satisfying 8 (g34N + 1)
local notation "Theta" => PolarisedAbelianScheme.ThetaTypeLocally g34Delta
local notation "spec(" φ ")" => Spec.map (CommRingCat.ofHom φ)

private def testProjection {n : ℕ} (M : OrdinaryModel n) (hn : 3 ≤ n)
    {B : Type} [CommRing B] (s : Spec (CommRingCat.of B) ⟶ CS) (X : PAS n Theta B) :
    X.val.A ⟶ (M.family hn).total.left :=
  (M.testIso hn B s X).inv.left ≫ pullback.fst (M.family hn).total.hom (M.pt B s X).1

private theorem testProjection_over {n : ℕ} (M : OrdinaryModel n) (hn : 3 ≤ n)
    {B : Type} [CommRing B] (s : Spec (CommRingCat.of B) ⟶ CS) (X : PAS n Theta B) :
    testProjection M hn s X ≫ (M.family hn).total.hom ≫ M.πM = X.val.f ≫ s := by
  let p := (M.pt B s X).1
  let u : X.val.A ⟶ pullback (M.family hn).total.hom p := (M.testIso hn B s X).inv.left
  have hs : p ≫ M.πM = s := (M.pt B s X).2
  have hw : u ≫ pullback.snd (M.family hn).total.hom p = X.val.f :=
    Over.w (M.testIso hn B s X).inv
  change (u ≫ pullback.fst (M.family hn).total.hom p) ≫
    (M.family hn).total.hom ≫ M.πM = X.val.f ≫ s
  calc
    _ = u ≫ pullback.snd (M.family hn).total.hom p ≫ p ≫ M.πM :=
      (Category.assoc _ _ _).trans (congrArg (u ≫ ·) (pullback.condition_assoc M.πM))
    _ = _ := by rw [hs, ← Category.assoc, hw]

private theorem testProjection_baseChange {n : ℕ} (M : OrdinaryModel n) (hn : 3 ≤ n)
    {B : Type} [CommRing B] [Algebra ℂ B] (φ : B →ₐ[ℂ] ℂ)
    (X : PAS n Theta B) (Y : PAS n Theta ℂ) (c : Y.val.A ⟶ X.val.A)
    (hc : IsLocalPullbackHom (spec(φ.toRingHom)) X.val Y.val c)
    (hpb : PolarisedAbelianScheme.IsPullback φ.toRingHom X.val Y.val) :
    c ≫ testProjection M hn (coefficientSpec B).hom X = testProjection M hn (𝟙 CS) Y := by
  let s := (coefficientSpec B).hom
  let p := (M.pt ℂ (𝟙 CS) Y).1
  have hp : p = spec(φ.toRingHom) ≫ (M.pt B s X).1 :=
    M.fine.pt_pullback B ℂ φ.toRingHom s (𝟙 CS) (coefficientSpecMap_comp_hom φ) X Y hpb
  obtain ⟨U, hU⟩ := exists_affineOpens_mem (p (default : CS))
  have hRange : Set.range p ⊆ U.1 := by
    rintro _ ⟨x, rfl⟩
    rw [Subsingleton.elim x (default : CS)]
    exact hU
  obtain ⟨ψ, hψ⟩ := exists_ringHom_comp_fromSpec p U hRange
  let hQ := G34HModForgetFrameCarrier.thetaTypeLocally_stable (N := g34N) (n := n) g34Delta
  let hUnit := G34HModForgetFrameCarrier.isUnit_natCast_of_three_le hn
  have hX := (M.fine.gluedFamily_fibreIso_spec hn hQ hUnit B s X).1
  have hY := (M.fine.gluedFamily_fibreIso_spec hn hQ hUnit ℂ (𝟙 CS) Y).1
  obtain ⟨eX, heX, hXcomp⟩ := hX ℂ φ.toRingHom U ψ (hp.symm.trans hψ) Y.val hpb c hc
  have hId : spec(RingHom.id ℂ) = 𝟙 CS := Spec.map_id _
  obtain ⟨eY, heY, hYcomp⟩ := hY ℂ (RingHom.id ℂ) U ψ
    (by rw [hId, Category.id_comp]; exact hψ) Y.val
    ((PolarisedAbelianScheme.IsPullback.congr_and_id (S' := ℂ)).2 Y.val) (𝟙 Y.val.A)
    (hId.symm ▸ isLocalPullbackHom_id Y.val)
  have hEq := isLocalPullbackHom_unique hn ψ hUnit heX heY
  calc
    c ≫ testProjection M hn s X = eX ≫ _ := hXcomp
    _ = eY ≫ _ := congrArg (· ≫ _) hEq
    _ = testProjection M hn (𝟙 CS) Y := (Category.id_comp _).symm.trans hYcomp |>.symm

private def chartTestMap {N n : ℕ} (M : OrdinaryModel n) (hn : 3 ≤ n)
    (hN : N = g34N) {B : Type} [CommRing B] [Algebra ℂ B]
    (X : FramedPolarisedAbelianScheme 8 N n B) (hθ : Theta B X.toPolarisedAbelianScheme) :
    Over.mk (X.f ≫ (coefficientSpec B).hom) ⟶ Over.mk ((M.family hn).total.hom ≫ M.πM) := by
  subst N
  let U : PAS n Theta B := ⟨X.toPolarisedAbelianScheme, hθ⟩
  exact Over.homMk (testProjection M hn (coefficientSpec B).hom U)
    (testProjection_over M hn (coefficientSpec B).hom U)

private theorem chartProjection_baseChange {N n : ℕ} (M : OrdinaryModel n) (hn : 3 ≤ n)
    (hN : N = g34N) {B : Type} [CommRing B] [Algebra ℂ B] (φ : B →ₐ[ℂ] ℂ)
    (X : FramedPolarisedAbelianScheme 8 N n B)
    (hθ : Theta B X.toPolarisedAbelianScheme)
    (Z : FramedPolarisedAbelianScheme 8 g34N n ℂ) (Y : PAS n Theta ℂ)
    (hZ : Z.toPolarisedAbelianScheme = Y.val)
    (hOver : Over.mk (g34_atChartRank hN Z).f = Over.mk Y.val.f)
    (c : (g34_atChartRank hN Z).A ⟶ X.A) (hc : FramedBaseChangeAlong φ.toRingHom X _ c) :
    (eqToIso hOver).inv.left ≫ c ≫ (chartTestMap M hn hN X hθ).left =
      testProjection M hn (𝟙 CS) Y := by
  subst N
  rcases Y with ⟨Y, hθY⟩
  change Z.toPolarisedAbelianScheme = Y at hZ
  subst Y
  let U : PAS n Theta B := ⟨X.toPolarisedAbelianScheme, hθ⟩
  change 𝟙 _ ≫ c ≫ testProjection M hn (coefficientSpec B).hom U = _
  rw [Category.id_comp]
  exact testProjection_baseChange M hn φ U ⟨Z.toPolarisedAbelianScheme, hθY⟩ c
    hc.polarized (isPullback_of_framedBaseChangeAlong hc)

private theorem continuous_graphPeriodShift (l : weil_period_Lattice (Fin 4 ⊕ Fin 4)) :
    Continuous (fun b : wtr_Domain 4 ↦ graphPeriodShift b l) := by
  apply continuous_pi
  intro i
  cases i
  all_goals
    simp only [graphPeriodShift, graphQuotientCoordinates, LinearMap.pi_apply, Sum.elim_inl,
      Sum.elim_inr, HodgeLean.Papers.wtr_toMat, Matrix.of_apply, LinearMap.sub_apply,
      LinearMap.sum_apply, LinearMap.smul_apply]
    apply continuous_const.sub
    apply continuous_finsetSum _
    intro i _
    exact ((continuous_apply _).comp continuous_subtype_val).smul continuous_const

set_option maxHeartbeats 400000 in
/-- In the chart's actual family, transport the straight loop of the fixed graph lattice
through the canonical glued-family fibre comparison.
Source: Severn, G34 v1.5, §2.1 `subsec:moduli`, TeX 149–151 and proof of `thm:transfer`,
TeX 369–371 (checked against source), for the family on the fixed lattice. -/
theorem continuous_ordinaryMarkedLoop_aux
    {n : ℕ} (M : OrdinaryModel n) [Smooth M.πM] (D : MarkedFibres n) (hn : 3 ≤ n)
    (l : weil_period_Lattice (Fin 4 ⊕ Fin 4)) :
    let S := Over.mk M.πM
    let A := M.family hn
    let q := G34PDBridge.paperClassifyingMap M.pt D.obj D.thetaType
    Continuous (fun z : (wtr_Domain 4) × UnitAddCircle ↦
      G34PDBridge.fibreIncl S A (q z.1)
        (Point.map (D.ordinaryIso M hn z.1).inv
          (abelianLatticeLoop ((F).univ z.1).X (FixedMarkings z.1 l) z.2))) := by
  classical
  let L := fun z : (wtr_Domain 4) × UnitAddCircle ↦
    G34PDBridge.fibreIncl (Over.mk M.πM) (M.family hn)
      (G34PDBridge.paperClassifyingMap M.pt D.obj D.thetaType z.1)
      (Point.map (D.ordinaryIso M hn z.1).inv
        (abelianLatticeLoop ((F).univ z.1).X (FixedMarkings z.1 l) z.2))
  change Continuous L
  let Q : ((wtr_Domain 4) × ℝ) → (wtr_Domain 4) × UnitAddCircle := fun z ↦ (z.1, ↑z.2)
  have hQ : IsOpenQuotientMap Q :=
    IsOpenQuotientMap.id.prodMap QuotientAddGroup.isOpenQuotientMap_mk
  apply hQ.continuous_comp_iff.mp
  refine continuous_iff_continuousAt.2 fun z ↦ ?_
  let b := z.1
  let f := graphCubeFrameAt b
  let hN := g34_graphCubeFrameAt_rank b
  obtain ⟨d, k, hDegree⟩ := markedFibres_retainedDegreeData hn D b
  obtain ⟨V⟩ := retainedCubic_nativeCoefficientChart n hDegree
  obtain ⟨flatChart⟩ := retainedCubic_nativeFlatChart hDegree V
  choose Fw hPolarised hBase hFrame using fun w : V.W ↦
    markedFibres_reframeAtChart D (b := b) w.val
  let δ (w : V.W) := eqToIso (hBase w) ≪≫ D.objIso w.val.val
  obtain ⟨e, _, hAdapted⟩ :=
    G34O1Theta.cTrimThetaAdapted_of_retainedFrames (b := b) D V.W Fw hPolarised δ hFrame
  obtain ⟨s, q, X, C, hmarks, hbase⟩ := retainedCubic_directB flatChart hn
    (fun w ↦ g34_atChartRank hN (Fw w)) δ
    (fun w j ↦ markedFibres_retainedLabel D (b := b) w.val (Fw w) (hPolarised w) (hBase w) j)
    V.marks hFrame V.holomorphic
  have hθ := retainedCubic_thetaType_of_evaluatedFrame
    («F» := fun w ↦ g34_atChartRank hN (Fw w)) C hmarks e (fun w ↦ hAdapted w.val)
  obtain ⟨hopen, hq⟩ := g34_retainedEvaluations_holomorphic V.holomorphic s q C.evaluationsOver
  let U := retainedPeriodOpen V.q₀ s hopen
  have hb : b ∈ U := by
    have h := mem_retainedPeriodOpen_of hopen C.centre
    rwa [V.centre] at h
  let w (p : U) := retainedPoint hopen p
  let B := Localization.Away s
  let a (p : U) := spec((q (w p)).toRingHom)
  let c (p : U) := (C.e (w p)).hom ≫ pullback.fst X.f (a p)
  have hc (p : U) :
      c p ≫ X.f = (g34_atChartRank hN (Fw (w p).val)).f ≫ a p :=
    (hbase (w p)).polarized.choose.w
  let incl : U × ℝ → (wtr_Domain 4) × ℝ := fun p ↦ (p.1.val, p.2)
  have hi : _root_.Topology.IsOpenEmbedding incl :=
    (U.isOpen.isOpenEmbedding_subtypeVal).prodMap _root_.Topology.IsOpenEmbedding.id
  have hz : incl (⟨b, hb⟩, z.2) = z := rfl
  rw [← hz]
  apply hi.continuousAt_iff.mp
  apply Continuous.continuousAt
  let P (p : U × ℝ) := G34PaperHmwcContinuity.graphPeriodPoint p.1.val p.2 l
  let Xℂ := Over.mk (X.f ≫ (coefficientSpec B).hom)
  let fibreMap (p : U) : Over.mk (g34_atChartRank hN (Fw (w p).val)).f ⟶ Xℂ :=
    Over.homMk (c p) (by
      change c p ≫ X.f ≫ (coefficientSpec B).hom = (g34_atChartRank hN (Fw (w p).val)).f
      rw [← Category.assoc, hc, Category.assoc]
      change _ ≫ ((coefficientSpecMap (q (w p))).left ≫ (coefficientSpec B).hom) = _
      rw [coefficientSpecMap_comp_hom]
      exact Category.comp_id (obj := Scheme) (g34_atChartRank hN (Fw (w p).val)).f)
  let x (p : U × ℝ) : ComplexPoint Xℂ := Point.map
    ((δ (w p.1).val).inv ≫ fibreMap p.1) (P p)
  let g := chartTestMap M hn hN X hθ
  have hl (p : U × ℝ) : ((L ∘ Q) ∘ incl) p = Point.map g (x p) := by
    let Y : PAS n Theta ℂ := ⟨(D.obj p.1.val).toPolarisedAbelianScheme, D.thetaType p.1.val⟩
    have he := chartProjection_baseChange M hn hN (q (w p.1)) X hθ (Fw (w p.1).val) Y
      (hPolarised (w p.1).val) (hBase (w p.1).val) (c p.1) (hbase (w p.1))
    have hLoop : P p = abelianLatticeLoop ((F).univ p.1.val).X (FixedMarkings p.1.val l) ↑p.2 :=
      G34PaperHmwcContinuity.graphPeriodPoint_eq_abelianLatticeLoop p.1.val p.2 l
    change G34PDBridge.fibreIncl (Over.mk M.πM) (M.family hn)
      (G34PDBridge.paperClassifyingMap M.pt D.obj D.thetaType p.1.val)
      (Point.map (D.ordinaryIso M hn p.1.val).inv
        (abelianLatticeLoop ((F).univ p.1.val).X (FixedMarkings p.1.val l) ↑p.2)) = _
    rw [← hLoop]
    apply Over.OverMorphism.ext
    change ((P p).left ≫ ((M.testIso hn ℂ (𝟙 CS) Y) ≪≫ D.objIso p.1.val).inv.left) ≫
        pullback.fst (M.family hn).total.hom (M.pt ℂ (𝟙 CS) Y).1 =
      ((P p).left ≫ (δ (w p.1).val).inv.left ≫ c p.1) ≫ g.left
    simp only [δ, Iso.trans_inv, Over.comp_left]
    let u := (D.objIso p.1.val).inv.left
    let v := (M.testIso hn ℂ (𝟙 CS) Y).inv.left
    let k := pullback.fst (M.family hn).total.hom (M.pt ℂ (𝟙 CS) Y).1
    let e := (eqToIso (hBase (w p.1).val)).inv.left
    change ((P p).left ≫ u ≫ v) ≫ k = ((P p).left ≫ (u ≫ e) ≫ c p.1) ≫ g.left
    calc
      _ = (P p).left ≫ u ≫ v ≫ k :=
        (Category.assoc (obj := Scheme) (P p).left (u ≫ v) k).trans
          (congrArg ((P p).left ≫ ·) (Category.assoc (obj := Scheme) u v k))
      _ = (P p).left ≫ u ≫ e ≫ c p.1 ≫ g.left :=
        (congrArg (fun j ↦ (P p).left ≫ u ≫ j) he).symm
      _ = _ := ((Category.assoc (obj := Scheme) (P p).left ((u ≫ e) ≫ c p.1) g.left).trans
          (congrArg ((P p).left ≫ ·) ((Category.assoc (obj := Scheme) (u ≫ e) (c p.1) g.left).trans
            (Category.assoc (obj := Scheme) u e (c p.1 ≫ g.left))))).symm
  rw [funext hl]
  apply (Point.continuous_map g).comp
  let J := Over.mk (pullback.snd (degreeProjectiveSpace f.n).hom (coefficientSpec B).hom ≫
    (coefficientSpec B).hom ≫ 𝟙 CS)
  let j : Xℂ ⟶ J := Over.homMk (C.model.hom ≫ C.J.subschemeι) (by
    change _ ≫ _ ≫ _ ≫ 𝟙 CS = _
    calc
      _ = (C.model.hom ≫ C.J.subschemeι ≫
          pullback.snd (degreeProjectiveSpace f.n).hom (coefficientSpec B).hom) ≫
          (coefficientSpec B).hom := by simp only [Category.assoc, Category.comp_id]
      _ = _ := congrArg (· ≫ (coefficientSpec B).hom) C.model_base)
  haveI : IsClosedImmersion j.left :=
    inferInstanceAs (IsClosedImmersion (C.model.hom ≫ C.J.subschemeι))
  apply (ComplexPoint.isEmbedding_map_of_closedImmersion j).continuous_iff.mpr
  apply (isEmbedding_pairMap (degreeProjectiveSpace f.n).hom (coefficientSpec B).hom (𝟙 CS)
    ).continuous_iff.mpr
  let v (p : U × ℝ) : f.domain × ((Fin 4 ⊕ Fin 4) → ℂ) := ((w p.1).val.val,
    (p.2 : ℂ) • graphPeriodShift p.1.val l)
  have hv : Continuous v :=
    (continuous_subtype_val.subtype_mk (fun p : U ↦ (w p).val.val.property)
      |>.comp continuous_fst).prodMk
      ((Complex.continuous_ofReal.comp continuous_snd).smul
        ((continuous_graphPeriodShift l).comp (continuous_subtype_val.comp continuous_fst)))
  let value (p : U × ℝ) := ((f.chart.2.2 (v p).1).choose_spec.2.2 (v p).2)
  let vec (p : U × ℝ) : {v : Fin (f.n + 1) → ℂ // v ≠ 0} :=
    ⟨f.values (v p), (value p).choose⟩
  let proj : Over.mk (ProjectiveSpace.toBase (Fin (f.n + 1)) CS) ⟶
      Over.mk ((degreeProjectiveSpace f.n).hom ≫ 𝟙 CS) :=
    Over.homMk (ProjSpace.projectiveSpaceIso ℂ f.n).hom
      (by rw [Category.comp_id]; exact ProjSpace.projectiveSpaceIso_hom_π ℂ f.n)
  let pr (p : U × ℝ) := Point.map proj (ComplexProjectiveSpace.vectorToComplexPoint
    (vec p).1 (vec p).2)
  have hpr : Continuous pr := (Point.continuous_map proj).comp
    (ComplexProjectiveSpace.continuous_vectorToComplexPoint.comp
      ((f.chart.1.continuous.comp hv).subtype_mk (fun p ↦ (vec p).2)))
  let eval (p : U × ℝ) : ComplexPoint (coefficientSpec B) :=
    (ComplexPoint.affineSpecEquiv B).symm (q (w p.1))
  have ha : Continuous eval :=
    (continuous_affineSpecEquiv_symm_comp (fun p : U ↦ q (w p)) fun r ↦
      anb_isHolFun_continuous (an_manifoldSpace (Fin (4 ^ 2) → ℂ) (wtr_Domain 4)).atlas
        (retainedPoint_holomorphic hopen q hq r)).comp continuous_fst
  let base : coefficientSpec B ⟶ Over.mk ((coefficientSpec B).hom ≫ 𝟙 CS) :=
    Over.homMk (𝟙 _) (by simp)
  have hpair (p : U × ℝ) :
      pairMap (degreeProjectiveSpace f.n).hom (coefficientSpec B).hom (𝟙 CS)
          (Point.map j (x p)) = (pr p, Point.map base (eval p)) := by
    letI : Algebra B ℂ := (q (w p.1)).toRingHom.toAlgebra
    have hretract := HodgeLean.Foundations.Library.Families.projSpace_map_comp_eq_id ℂ B
      (RingHom.ext (q (w p.1)).commutes) f.n
    apply Prod.ext
    · apply Over.OverMorphism.ext
      simp only [pairMap, Point.map, Over.comp_left, Over.homMk_left, j, x, fibreMap,
        Category.assoc, Prod.fst]
      change (P p).left ≫ (δ (w p.1).val).inv.left ≫ c p.1 ≫ C.model.hom ≫
          C.J.subschemeι ≫ pullback.fst (degreeProjectiveSpace f.n).hom (coefficientSpec B).hom =
        ComplexProjectiveSpace.vectorToProjectiveSpace (vec p).1 (vec p).2 ≫
          (ProjSpace.projectiveSpaceIso ℂ f.n).hom
      have hproj : c p.1 ≫ C.model.hom ≫ C.J.subschemeι ≫
          pullback.fst (degreeProjectiveSpace f.n).hom (coefficientSpec B).hom =
          (g34_atChartRank hN (Fw (w p.1).val)).frame.toProj := by
        calc
          _ = (c p.1 ≫ X.frame.toProj) ≫ ProjSpace.map ℂ B f.n :=
            (congrArg (c p.1 ≫ ·) C.model_proj).trans (Category.assoc _ _ _).symm
          _ = ((g34_atChartRank hN (Fw (w p.1).val)).frame.toProj ≫
              ProjSpace.map B ℂ f.n) ≫ ProjSpace.map ℂ B f.n :=
            congrArg (· ≫ ProjSpace.map ℂ B f.n)
              ((Category.assoc _ _ _).trans (C.e_embedded (w p.1)))
          _ = _ := by rw [Category.assoc, hretract, Category.comp_id]
      have hcancel : (δ (w p.1).val).inv.left ≫ (δ (w p.1).val).hom.left = 𝟙 _ :=
        congrArg CommaMorphism.left (δ (w p.1).val).inv_hom_id
      have hframe : (g34_atChartRank hN (Fw (w p.1).val)).frame.toProj =
          (δ (w p.1).val).hom.left ≫ retainedCubicImmersion (b := b) (w p.1).val.val :=
        hFrame (w p.1).val
      rw [hproj, hframe]
      let r := retainedCubicImmersion (b := b) (w p.1).val.val
      have hcancel' : (δ (w p.1).val).inv.left ≫ (δ (w p.1).val).hom.left ≫ r = r :=
        (Category.assoc (obj := Scheme) _ _ r).symm.trans
          ((congrArg (· ≫ r) hcancel).trans (Category.id_comp r))
      exact (congrArg ((P p).left ≫ ·) hcancel').trans
        ((Category.assoc _ _ _).symm.trans
          (congrArg (· ≫ (ProjSpace.projectiveSpaceIso ℂ f.n).hom) (value p).choose_spec))
    · apply Over.OverMorphism.ext
      simp only [pairMap, Point.map, Over.comp_left, Over.homMk_left, j, x, fibreMap,
        Category.assoc, Prod.snd]
      change (P p).left ≫ (δ (w p.1).val).inv.left ≫ c p.1 ≫ C.model.hom ≫
          C.J.subschemeι ≫ pullback.snd (degreeProjectiveSpace f.n).hom (coefficientSpec B).hom =
        a p.1 ≫ 𝟙 _
      have hp : (P p).left ≫ (δ (w p.1).val).inv.left ≫
          (g34_atChartRank hN (Fw (w p.1).val)).f = 𝟙 CS :=
        (Category.assoc _ _ _).symm.trans (Over.w (Point.map (δ (w p.1).val).inv (P p)))
      have hcoefficient : c p.1 ≫ C.model.hom ≫ C.J.subschemeι ≫
          pullback.snd (degreeProjectiveSpace f.n).hom (coefficientSpec B).hom =
          (g34_atChartRank hN (Fw (w p.1).val)).f ≫ a p.1 :=
        (congrArg (c p.1 ≫ ·) C.model_base).trans (hc p.1)
      calc
        _ = (P p).left ≫ (δ (w p.1).val).inv.left ≫
            (g34_atChartRank hN (Fw (w p.1).val)).f ≫ a p.1 :=
          congrArg (fun k ↦ (P p).left ≫ (δ (w p.1).val).inv.left ≫ k) hcoefficient
        _ = ((P p).left ≫ (δ (w p.1).val).inv.left ≫
            (g34_atChartRank hN (Fw (w p.1).val)).f) ≫ a p.1 :=
          (congrArg ((P p).left ≫ ·) (Category.assoc (obj := Scheme) _ _ (a p.1)).symm).trans
            (Category.assoc (obj := Scheme) _ _ (a p.1)).symm
        _ = _ := (congrArg (· ≫ a p.1) hp).trans
          ((Category.id_comp (obj := Scheme) (a p.1)).trans (Category.comp_id (a p.1)).symm)
  have hfun : pairMap (degreeProjectiveSpace f.n).hom (coefficientSpec B).hom (𝟙 CS) ∘
      Point.map j ∘ x = fun p ↦ (pr p, Point.map base (eval p)) := funext hpair
  rw [hfun]
  exact hpr.prodMk ((Point.continuous_map base).comp ha)

#print axioms isLocallyConstant_transportedPeriod_aux
#print axioms continuous_ordinaryClassifyingMap_of_markedFibres_aux
#print axioms continuous_ordinaryMarkedLoop_aux

end G34

end HodgeLean.Foundations.Library.Families.PeriodMarkingRigidity
