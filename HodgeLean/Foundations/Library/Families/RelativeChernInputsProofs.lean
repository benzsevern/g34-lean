module

public import HodgeLean.Foundations.CupProductOfNatural
public import HodgeLean.Foundations.Library.ChernWhitney.LineChernAnalytificationDefs
public import HodgeLean.Foundations.Library.Curves.Picard.LineBundles.FrameCocycle
public import HodgeLean.Foundations.Library.Families.RelativePolarizationMarkingDefs
import HodgeLean.Foundations.Library.Families.RelativeChernInputsFrames
import HodgeLean.Foundations.Library.ChernWhitney.LineChernExponentialSteps
import HodgeLean.Foundations.LefschetzOneOne.StageTwo.FramePicardProofs

/-! # Proof targets for the Chern comparison and local period frames -/

public section

open AlgebraicGeometry CategoryTheory
open HodgeLean.Adapters HodgeLean.RealDefs HodgeLean.Foundations.Program
open HodgeLean.Foundations.Curves.Picard.LineBundles
open HodgeLean.Foundations.CupProductOfNatural (sheafPullbackLinear)
open HodgeLean.Foundations.Library.ChernWhitney
open HodgeLean.Foundations.Library.Families.PolarisedAbelianSchemeOfGrpObj
open scoped CategoryTheory.MonObj

namespace HodgeLean.Foundations.Library.Families.RelativePolarizationMarking

open AlgebraicTopology.Singular (cohomologyMap cohomologyMap_comp cohomologyMap_id) in
open HodgeLean.Foundations.LefschetzOneOne HodgeLean.Foundations.LefschetzOneOne.StageTwo in
open CategoryTheory.Limits in
theorem markedSlice_lineFirstChern_eq_fibreChernClass_aux
    {B : Type} [TopologicalSpace B] (M : Over (Spec ↧ℂ))
    (A : RelativeAbelianScheme M.left) (q : B → ComplexPoint M)
    (L : Line A.total.left)
    (hP : ∀ b, IsProjective (b1_complexFiber A (q b)).total.hom)
    (X : Over (Spec ↧ℂ)) [GrpObj X] [IsIntegral X.left] [Smooth X.hom] [IsProjective X.hom]
    [CompactSpace (ComplexPoint X)] [T2Space (ComplexPoint X)]
    (mark : IntegralProductMarking A q X hP) (b : B) :
    let a (y : ComplexPoint X) := relTorus_fibreIncl M A (q b) (mark.fibre b y)
    let c := L.frameCover.cocycle
    ∀ (core : VectorBundleCore ℂ (ComplexPoint X) (Fin 1 → ℂ) c.I),
      (∀ i, core.baseSet i = { y | (a y).underlying ∈ c.opens i }) →
      (∀ i j y, y ∈ core.baseSet i → y ∈ core.baseSet j →
        core.coordChange i j y =
          Point.evaluate (c.opens i ⊓ c.opens j)
            (c.value i j _ inf_le_left inf_le_right : Γ(A.total.left, c.opens i ⊓ c.opens j))
            (a y) • ContinuousLinearMap.id ℂ (Fin 1 → ℂ)) →
      lineFirstChern (lineOfCore core) =
        cupComparison X 2 (sheafPullbackLinear
          (TopCat.ofHom ⟨mark.fibre b, (mark.fibre b).continuous⟩) 2
          (fibreChernClass A L (q b) (hP b))) := by
  intro a c core hbase hcoord
  letI : IsProjective (b1_complexFiber A (q b)).total.hom := hP b
  letI : IsIntegral (b1_complexFiber A (q b)).total.left :=
    b1_baseChange_isIntegral_of_field A (q b).left
  let Y := (b1_complexFiber A (q b)).total
  let Z : Over (Spec ↧ℂ) := Over.mk (A.total.hom ≫ M.hom)
  -- The fibre inclusion as a morphism over `Spec ℂ`.
  let f : Y ⟶ Z := Over.homMk (pullback.fst A.total.hom (q b).left) (by
    change pullback.fst A.total.hom (q b).left ≫ A.total.hom ≫ M.hom =
      pullback.snd A.total.hom (q b).left
    rw [← Category.assoc, pullback.condition, Category.assoc, Over.w (q b)]
    exact Category.comp_id _)
  let φ : TopCat.of (ComplexPoint X) ⟶ TopCat.of (ComplexPoint Y) :=
    TopCat.ofHom ⟨mark.fibre b, (mark.fibre b).continuous⟩
  let j : C(ComplexPoint Y, ComplexPoint X) :=
    ⟨(mark.fibre b).symm, (mark.fibre b).symm.continuous⟩
  have hj (y : ComplexPoint Y) : a (j y) = Point.map f y := by
    change relTorus_fibreIncl M A (q b) (mark.fibre b ((mark.fibre b).symm y)) = _
    rw [Homeomorph.apply_symm_apply]
    exact Over.OverMorphism.ext rfl
  have hbase' (i : c.I) : j ⁻¹' core.baseSet i = Point.overOpen (f.left ⁻¹ᵁ c.opens i) := by
    ext y
    rw [Set.mem_preimage, hbase i, ← Point.mem_overOpen_map_iff f y, ← hj y]
    rfl
  have htrans' (i k : c.I) (y : ComplexPoint Y)
      (hy : y ∈ Point.overOpen (f.left ⁻¹ᵁ (c.opens i ⊓ c.opens k))) :
      core.coordChange i k (j y) =
        Point.evaluate (f.left ⁻¹ᵁ (c.opens i ⊓ c.opens k))
          (f.left.app _ (c.value i k _ inf_le_left inf_le_right :
            Γ(A.total.left, c.opens i ⊓ c.opens k))) y •
          ContinuousLinearMap.id ℂ (Fin 1 → ℂ) := by
    have hmem : (a (j y)).underlying ∈ c.opens i ⊓ c.opens k := by
      rw [hj y]
      exact (Point.mem_overOpen_map_iff f y _).2 hy
    have hi : j y ∈ core.baseSet i := by
      rw [hbase i]
      exact (TopologicalSpace.Opens.mem_inf.1 hmem).1
    have hk : j y ∈ core.baseSet k := by
      rw [hbase k]
      exact (TopologicalSpace.Opens.mem_inf.1 hmem).2
    rw [hcoord i k (j y) hi hk, hj y, Point.evaluate_map f]
  let A' := AnalyticPullback.analytifiedLine Y (L.pullback f.left)
  let F : FrameExtension A' := Classical.choice (frameExtension_exists_aux A')
  obtain ⟨D, hD⟩ := exists_analyticFrames_of_evaluatedPullback (Z := Z) L f j core hbase'
    (fun i k y hy ↦ htrans' i k y hy)
  have hpull := pullbackLineFirstChern_eq_exponentialBoundary Y (lineOfCore core) j D A' F hD
  -- The minus sign in the frame class cancels the minus sign in the exponential boundary.
  have hsign : fibreChernClass A L (q b) (hP b) =
      Sheaf.H.map.{0} ((TopCat.Sheaf.constantFunctor (TopCat.of (ComplexPoint Y))).map
        (AddCommGrpCat.ofHom (Int.castAddHom ℚ))) 2
        (Sheaf.H.δ.{0} (exponentialSequence Y).choose_spec 1 2 rfl F.picardClass) := by
    have hframe : framePicardMap Y (analyticLineClass Y A') = -F.picardClass := by
      change -(Classical.choice (frameExtension_exists_aux A')).picardClass = -F.picardClass
      exact congrArg Neg.neg (frameExtension_class_invariant_aux _ F ⟨Iso.refl _⟩)
    change Sheaf.H.map.{0} ((TopCat.Sheaf.constantFunctor (TopCat.of (ComplexPoint Y))).map
        (AddCommGrpCat.ofHom (Int.castAddHom ℚ))) 2
        (-(Sheaf.H.δ.{0} (exponentialSequence Y).choose_spec 1 2 rfl
          (framePicardMap Y (analyticLineClass Y A')))) = _
    simp only [hframe, map_neg, neg_neg]
  have hid : φ ≫ TopCat.ofHom j = 𝟙 _ :=
    TopCat.ext fun x ↦ (mark.fibre b).symm_apply_apply x
  calc lineFirstChern (lineOfCore core)
      = cohomologyMap ℚ 2 (φ ≫ TopCat.ofHom j) (lineFirstChern (lineOfCore core)) := by
        rw [hid, cohomologyMap_id, LinearMap.id_apply]
    _ = cohomologyMap ℚ 2 φ (lineFirstChern (pullbackBundle (lineOfCore core) j)) := by
        rw [cohomologyMap_comp, LinearMap.comp_apply, lineFirstChern_pullback]
    _ = cohomologyMap ℚ 2 φ (cupComparison Y 2 (fibreChernClass A L (q b) (hP b))) := by
        rw [hpull, hsign]
    _ = _ := (HodgeLean.Foundations.CupProductOfNatural.cupComparison_sheafPullback
      X φ 2 _).symm

theorem exists_continuous_markedPeriodFrames_aux
    {B : Type} [TopologicalSpace B] (M : Over (Spec ↧ℂ))
    (A : RelativeAbelianScheme M.left) (q : B → ComplexPoint M)
    (hP : ∀ b, IsProjective (b1_complexFiber A (q b)).total.hom)
    (X : Over (Spec ↧ℂ)) [GrpObj X] [IsIntegral X.left] [Smooth X.hom] [IsProjective X.hom]
    (mark : IntegralProductMarking A q X hP) (b₀ : B) :
    letI : ∀ b, IsProjective (b1_complexFiber A (q b)).total.hom := hP
    letI : ∀ b, IsIntegral (b1_complexFiber A (q b)).total.left :=
      fun b ↦ b1_baseChange_isIntegral_of_field A (q b).left
    ∃ (U : TopologicalSpace.Opens B) (_ : b₀ ∈ U) (r : ℕ)
      (frame : ∀ b : U, (Fin r → ℂ) ≃ₗ[ℂ]
        (Fin (TopologicalSpace.dim (b1_complexFiber A (q b)).total.left) → ℂ)),
      ∀ w : abelianPeriodLattice X,
        Continuous (fun b : U ↦ (frame b).symm (mark.lattice b w).val) := by
  obtain ⟨U, hU, r, frame, hcover⟩ :=
    RelativeChernInputsFrames.exists_local_coveringFrame M A q
      (mark.continuous_base (1 : ComplexPoint X)) hP b₀
  obtain ⟨W, hW, hWU, hLift⟩ :=
    RelativeChernInputsFrames.coveringFrame_liftEndpoint_eq_markedLattice mark b₀ hU frame hcover
  refine ⟨W, hW, r, fun b ↦ frame (TopologicalSpace.Opens.inclusion hWU b), ?_⟩
  intro w
  obtain ⟨lift, _, hEndpoint⟩ := hLift w
  have hStart : Continuous (fun b : W ↦ lift (0, b)) :=
    lift.continuous.comp (continuous_const.prodMk continuous_id)
  have hFinish : Continuous (fun b : W ↦ lift (1, b)) :=
    lift.continuous.comp (continuous_const.prodMk continuous_id)
  exact (hFinish.sub hStart).congr hEndpoint

#print axioms markedSlice_lineFirstChern_eq_fibreChernClass_aux
#print axioms exists_continuous_markedPeriodFrames_aux

end HodgeLean.Foundations.Library.Families.RelativePolarizationMarking
