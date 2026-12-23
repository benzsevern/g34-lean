module

public import HodgeLean.Foundations.Library.Families.WeilAnalyticGeneratorClassStepsDefs
public import HodgeLean.Foundations.Library.Families.WeilAnalyticGeneratorRosatiClassDefs
public import HodgeLean.Foundations.Library.Curves.Picard.LineBundles.PullbackLines
public import HodgeLean.Adapters.CupProductOf
public import HodgeLean.Foundations.Library.Families.ComplexRosatiUnitsDefs
import HodgeLean.Adapters.AbelianHomPullback
import HodgeLean.Foundations.Library.ChernWhitney.LineChernAnalytificationSteps
import HodgeConjecture.Lemmas.AlgebraicGeometry.ComplexPoint.ProjectiveCompact
import HodgeConjecture.Lemmas.AlgebraicGeometry.ComplexPoint.ProjectiveHausdorff
import HodgeLean.Adapters.AbelianHomPullbackDegrees
import HodgeLean.Foundations.LefschetzOneOne.ModuleTransport
import HodgeLean.Foundations.LefschetzOneOne.StageTwo.AnalytifiedTensorPicard
import HodgeLean.Foundations.LefschetzOneOne.StageTwo.TrivialFrameSplitting
import HodgeLean.Foundations.Library.Families.WeilAnalyticGeneratorFieldInputsProofs
import HodgeLean.Ported.FLT.Theorems.Thm_AlgebraicGeometry_Scheme_Modules_IsInvertible_dual_monoidalV2
import HodgeLean.RealDefs.F1569
import HodgeLean.Ported.FLT.Definitions.Def_AlgebraicGeometry_ModulesRigidify
import HodgeLean.Ported.FLT.Theorems.Thm_AlgebraicGeometry_Scheme_Modules_IsInvertible_pullback_dual_monoidalV2
import HodgeLean.Ported.NYLL.SchemeTheory.Modules.Tensor.PullbackMonoidal
import HodgeLean.Ported.FLT.Theorems.Thm_AlgebraicGeometry_RelPicard_RigidifiedLineBundle_nonempty_iso_unit_of_forall_pullbackAlong_point
import HodgeLean.Foundations.Library.Families.CocycleCoboundaryIsoSteps
import HodgeLean.Foundations.Library.Families.FlatLineCoordinates
import HodgeLean.Foundations.Library.Families.ComplexRosatiCocycleSteps
import HodgeLean.Foundations.Library.Families.FLTMarkedRepProofs
import HodgeLean.Foundations.Library.Families.ComplexRosatiTranslateTools
import HodgeLean.Foundations.Program.G34Native.Assembly.G34PaperHmwcB4ChernProofs
import HodgeLean.Foundations.Library.Analytic.GAGALineIsomorphism
import HodgeLean.Foundations.Library.Analytic.GAGALineCompletionSteps

/-! # Classical inputs of the class steps of an analytic generator (bodies)

Bodies of the classical inputs that `WeilAnalyticGeneratorClassStepsProofs` needs.
All are filled here; the translation statement uses the coboundary step S5
(`CocycleCoboundaryIsoSteps.nonempty_analytify_iso_of_cocycleCoordinates_coboundary`).

* `rationalChernClass_analytifiedPicardClass_pullback_aux`: naturality of the rational first Chern
  class of an algebraic line along a morphism of smooth projective integral complex schemes.
* `productLineClass_mumfordPullbackLine_eq_sum_aux`: the Künneth class of the Mumford bundle
  `m^*L ⊗ p₁^*L^∨ ⊗ p₂^*L^∨` pulled back along `u × v`.
* `nonempty_iso_of_productLineClass_eq_aux`: seesaw on `X ×_ℂ X`, assembled from
  `nonempty_sliceAt_iso_of_productLineClass_eq_zero_aux` (constant slices, from the translation
  statement) and `nonempty_iso_unit_of_forall_sliceAt_of_axisSnd_aux` (FLT rigidified seesaw).
* `nonempty_pullback_translateSnd_iso_of_productLineClass_eq_zero_aux`: a class-zero line on
  `X ×_ℂ X` is fixed by the translation by `(0, τ)`. -/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open HodgeLean.RealDefs HodgeLean.Adapters HodgeLean.Foundations
open HodgeLean.Foundations.Library.Families.WeilAnalyticGenerator
open HodgeLean.Foundations.Library.Families.WeilAnalyticGeneratorClassSteps
open scoped CategoryTheory.MonObj

namespace HodgeLean.Foundations.Library.Families.WeilAnalyticGeneratorClassInputsProofs

/-- The first projection `X ×_ℂ X ⟶ X` in `Over (Spec ℂ)`. -/
local macro "pr₁[" X:term "]" : term =>
  `((Over.homMk (pullback.fst ($X).f ($X).f) rfl :
    Over.mk (pullback.fst ($X).f ($X).f ≫ ($X).f) ⟶ Over.mk ($X).f))
/-- The second projection `X ×_ℂ X ⟶ X` in `Over (Spec ℂ)`. -/
local macro "pr₂[" X:term "]" : term =>
  `((Over.homMk (pullback.snd ($X).f ($X).f) pullback.condition.symm :
    Over.mk (pullback.fst ($X).f ($X).f ≫ ($X).f) ⟶ Over.mk ($X).f))
/-- The degree `(1, 1)` cup product on `X ×_ℂ X`. -/
local macro "cup₁₁[" X:term "]" : term =>
  `((cupProductOf (Over.mk (pullback.fst ($X).f ($X).f ≫ ($X).f))).cup (rfl : 1 + 1 = 2))
/-- The axis `X → X ×_ℂ X`, `x ↦ (x, 0)`. -/
local macro "axisFst[" X:term "]" : term =>
  `(pullback.lift (𝟙 ($X).A) (($X).L.one ($X).f).1
    (by rw [Category.id_comp, (($X).L.one ($X).f).2]))
/-- The axis `X → X ×_ℂ X`, `x ↦ (0, x)`. -/
local macro "axisSnd[" X:term "]" : term =>
  `(pullback.lift (($X).L.one ($X).f).1 (𝟙 ($X).A)
    (by rw [Category.id_comp, (($X).L.one ($X).f).2]))

/-- Naturality of `rationalChernClass ∘ analytifiedPicardClass` along `f`: the class `c` on the
compact space `X(ℂ)` of `ChernWhitney.exists_rationalChernClass_on_compact_pullback` (for `L` and the
identity evaluation) pulls back along `g(ℂ)` to the class of `g^*L` for every `g` into `X`; at
`g = 𝟙` it is the class of `L` (`pullbackId`), at `g = f` it is the class of `f^*L`. -/
theorem rationalChernClass_analytifiedPicardClass_pullback_aux
    {X Y : Over (Spec (CommRingCat.of ℂ))}
    [IsIntegral X.left] [Smooth X.hom] [IsProjective X.hom]
    [IsIntegral Y.left] [Smooth Y.hom] [IsProjective Y.hom] (f : Y ⟶ X)
    (L : Curves.Picard.LineBundles.Line X.left) :
    LefschetzOneOne.rationalChernClass Y
        (LefschetzOneOne.StageTwo.analytifiedPicardClass Y (L.pullback f.left)) =
      homPullback f 2 (LefschetzOneOne.rationalChernClass X
        (LefschetzOneOne.StageTwo.analytifiedPicardClass X L)) := by
  obtain ⟨c, hc⟩ := ChernWhitney.exists_rationalChernClass_on_compact_pullback
    (T := ComplexPoint X) L (ContinuousMap.id (ComplexPoint X))
  have hstep : ∀ (Z : Over (Spec (CommRingCat.of ℂ))) [IsIntegral Z.left] [Smooth Z.hom]
      [IsProjective Z.hom] (g : Z ⟶ X),
      homPullback g 2 ((cupComparison X 2).symm c) =
        LefschetzOneOne.rationalChernClass Z
          (LefschetzOneOne.StageTwo.analytifiedPicardClass Z (L.pullback g.left)) := by
    intro Z _ _ _ g
    rw [← LefschetzOneOne.StageTwo.framePicardMap_analytification Z (L.pullback g.left)
      (LefschetzOneOne.StageTwo.AnalyticPullback.analytifiedLine Z (L.pullback g.left))
      ⟨Iso.refl _⟩]
    apply (cupComparison Z 2).injective
    rw [← hc Z g (Point.continuousMap g) (fun _ ↦ rfl)]
    simp [homPullback]
  have hid : (cupComparison X 2).symm c = LefschetzOneOne.rationalChernClass X
      (LefschetzOneOne.StageTwo.analytifiedPicardClass X L) := by
    have h := hstep X (𝟙 X)
    rw [spec_homPullback_id, LinearMap.id_apply] at h
    rw [h]
    exact congrArg (LefschetzOneOne.rationalChernClass X)
      ((LefschetzOneOne.StageTwo.framePicardMap_analytification X (L.pullback (Over.Hom.left (𝟙 X)))
        (LefschetzOneOne.StageTwo.AnalyticPullback.analytifiedLine X L)
        ⟨(LefschetzOneOne.analytifyModules X).mapIso
          ((Scheme.Modules.pullbackId X.left).app L.module)⟩).symm.trans
        (LefschetzOneOne.StageTwo.framePicardMap_analytification X L _ ⟨Iso.refl _⟩))
  rw [← hid]
  exact (hstep Y f).symm

/-- The addition `X ×_ℂ X ⟶ X` in `Over (Spec ℂ)`. -/
local macro "add[" X:term "]" : term =>
  `((Over.homMk (Polarisation.addMor ($X).f ($X).L) (Polarisation.addMor_over ($X).f ($X).L) :
    Over.mk (pullback.fst ($X).f ($X).f ≫ ($X).f) ⟶ Over.mk ($X).f))
/-- The morphism `u × v : X ×_ℂ X ⟶ X ×_ℂ X` of schemes. -/
local macro "lift[" X:term ", " u:term ", " v:term "]" : term =>
  `(pullback.lift (pullback.fst ($X).f ($X).f ≫ ($u).left) (pullback.snd ($X).f ($X).f ≫ ($v).left)
    (by
      have hu : ($u).left ≫ ($X).f = ($X).f := Over.w $u
      have hv : ($v).left ≫ ($X).f = ($X).f := Over.w $v
      rw [Category.assoc, Category.assoc, hu, hv]
      exact pullback.condition))

section KunnethSteps

open LefschetzOneOne LefschetzOneOne.StageTwo LefschetzOneOne.StageTwo.AnalyticPullback
open MonoidalCategory

variable {Z : Over (Spec (CommRingCat.of ℂ))} [IsIntegral Z.left] [Smooth Z.hom]
  [IsProjective Z.hom]

/-- Lines with isomorphic modules have the same rational class. -/
private theorem chernClass_eq_of_iso (L L' : Curves.Picard.LineBundles.Line Z.left)
    (e : L.module ≅ L'.module) :
    rationalChernClass Z (analytifiedPicardClass Z L) =
      rationalChernClass Z (analytifiedPicardClass Z L') :=
  congrArg (rationalChernClass Z)
    ((framePicardMap_analytification Z L (analytifiedLine Z L')
      ⟨(analytifyModules Z).mapIso e⟩).symm.trans
      (framePicardMap_analytification Z L' (analytifiedLine Z L') ⟨Iso.refl _⟩))

/-- A line whose module is the monoidal tensor of two lines has the sum of their classes
(`tensorIsoSheafify` and `framePicardMap_analytified_tensor`). -/
private theorem chernClass_eq_add_of_iso_tensor (L L' T : Curves.Picard.LineBundles.Line Z.left)
    (e : T.module ≅ L.module ⊗ L'.module) :
    rationalChernClass Z (analytifiedPicardClass Z T) =
      rationalChernClass Z (analytifiedPicardClass Z L) +
        rationalChernClass Z (analytifiedPicardClass Z L') := by
  rw [chernClass_eq_of_iso T (L.tensor L')
      (e ≪≫ (Scheme.Modules.tensorIsoSheafify L.module L'.module).symm),
    ← framePicardMap_analytification Z (L.tensor L') (analytifiedLine Z (L.tensor L'))
      ⟨Iso.refl _⟩,
    framePicardMap_analytified_tensor, map_add,
    framePicardMap_analytification Z L (analytifiedLine Z L) ⟨Iso.refl _⟩,
    framePicardMap_analytification Z L' (analytifiedLine Z L') ⟨Iso.refl _⟩]

/-- The trivial line has class zero. -/
private theorem chernClass_trivialLine :
    rationalChernClass Z
      (analytifiedPicardClass Z (Curves.Picard.LineBundles.trivialLine Z.left)) = 0 := by
  rw [← framePicardMap_analytification Z _ (trivialAnalyticLine Z)
      ⟨trivialAnalyticComparison Z⟩,
    SplitFrame.framePicardMap_trivial, map_zero]

/-- A line `D` with `L ⊗ D ≅ 𝒪` has the negative class of `L`. -/
private theorem chernClass_eq_neg_of_iso_unit (L D : Curves.Picard.LineBundles.Line Z.left)
    (e : L.module ⊗ D.module ≅ 𝟙_ Z.left.Modules) :
    rationalChernClass Z (analytifiedPicardClass Z D) =
      -rationalChernClass Z (analytifiedPicardClass Z L) := by
  have h := chernClass_eq_add_of_iso_tensor L D
    (Curves.Picard.LineBundles.trivialLine Z.left) e.symm
  rw [chernClass_trivialLine] at h
  exact (neg_eq_of_add_eq_zero_right h.symm).symm

end KunnethSteps

/-- The line on `X ×_ℂ X` whose module is the Mumford bundle `m^*L ⊗ (p₁^*L^∨ ⊗ p₂^*L^∨)`. -/
private def mumfordLine {g d n : ℕ} (X : PolarisedAbelianScheme g d n ℂ) :
    Curves.Picard.LineBundles.Line (pullback X.f X.f) where
  module := Polarisation.mumfordBundle X.f X.L X.pol
  trivial y := by
    obtain ⟨W, hy, ⟨e⟩⟩ :=
      (WeilAnalyticGeneratorFieldInputsProofs.isInvertible_mumfordBundle X).exists_trivialization y
    exact ⟨W, hy, ⟨(Scheme.Modules.restrictFunctorIsoPullback W.ι).app _ ≪≫ e⟩⟩

/-- The dual of the polarisation, as a line. -/
private def dualPolarisationLine {g d n : ℕ} (X : PolarisedAbelianScheme g d n ℂ) :
    Curves.Picard.LineBundles.Line X.A where
  module := Scheme.Modules.dual X.pol
  trivial y := by
    obtain ⟨W, hy, ⟨e⟩⟩ :=
      (Scheme.Modules.IsInvertible.dual_monoidalV2 X.pol_isInvertible).1.exists_trivialization y
    exact ⟨W, hy, ⟨(Scheme.Modules.restrictFunctorIsoPullback W.ι).app _ ≪≫ e⟩⟩

/-- The class of the Mumford bundle: `m^* c - p₁^* c - p₂^* c` for the polarisation class `c`. -/
private theorem productLineClass_mumfordLine {g d n : ℕ} (X : PolarisedAbelianScheme g d n ℂ) :
    haveI : IsIntegral X.A := FLTComplexAdapters.isIntegral_left X
    haveI : IsProjective X.f := FLTComplexAdapters.isProjective_hom X
    haveI : Smooth X.f := X.bundle.smooth
    haveI : IsIntegral (Over.mk (pullback.fst X.f X.f ≫ X.f)).left :=
      isIntegral_pullback_of_isAlgClosed ℂ X.A X.A X.f X.f
    haveI : Smooth (Over.mk (pullback.fst X.f X.f ≫ X.f)).hom :=
      (inferInstance : Smooth (pullback.fst X.f X.f ≫ X.f))
    haveI : IsProjective (Over.mk (pullback.fst X.f X.f ≫ X.f)).hom :=
      spec_g3c_isProjective_pullback X.f X.f
    productLineClass X (mumfordLine X) =
      homPullback add[X] 2 (polarisationClass X) - homPullback pr₁[X] 2 (polarisationClass X) -
        homPullback pr₂[X] 2 (polarisationClass X) := by
  haveI : IsIntegral X.A := FLTComplexAdapters.isIntegral_left X
  haveI : IsProjective X.f := FLTComplexAdapters.isProjective_hom X
  haveI : Smooth X.f := X.bundle.smooth
  haveI : IsIntegral (Over.mk (pullback.fst X.f X.f ≫ X.f)).left :=
    isIntegral_pullback_of_isAlgClosed ℂ X.A X.A X.f X.f
  haveI : Smooth (Over.mk (pullback.fst X.f X.f ≫ X.f)).hom :=
    (inferInstance : Smooth (pullback.fst X.f X.f ≫ X.f))
  haveI : IsProjective (Over.mk (pullback.fst X.f X.f ≫ X.f)).hom :=
    spec_g3c_isProjective_pullback X.f X.f
  let Ld := dualPolarisationLine X
  have hLd : LefschetzOneOne.rationalChernClass (Over.mk X.f)
      (LefschetzOneOne.StageTwo.analytifiedPicardClass (Over.mk X.f) Ld) = -polarisationClass X :=
    chernClass_eq_neg_of_iso_unit (Z := Over.mk X.f) (polarisationLine X) Ld
      (Scheme.Modules.IsInvertible.dual_monoidalV2 X.pol_isInvertible).2.some
  have hM := chernClass_eq_add_of_iso_tensor (Z := Over.mk (pullback.fst X.f X.f ≫ X.f))
    ((polarisationLine X).pullback (add[X]).left)
    ((Ld.pullback (pr₁[X]).left).tensor (Ld.pullback (pr₂[X]).left)) (mumfordLine X)
    (MonoidalCategory.whiskerLeftIso _
      (Scheme.Modules.tensorIsoSheafify (Ld.pullback (pr₁[X]).left).module
        (Ld.pullback (pr₂[X]).left).module).symm)
  have hT := chernClass_eq_add_of_iso_tensor (Z := Over.mk (pullback.fst X.f X.f ≫ X.f))
    (Ld.pullback (pr₁[X]).left)
    (Ld.pullback (pr₂[X]).left) ((Ld.pullback (pr₁[X]).left).tensor (Ld.pullback (pr₂[X]).left))
    (Scheme.Modules.tensorIsoSheafify _ _)
  unfold productLineClass
  rw [hM, hT, rationalChernClass_analytifiedPicardClass_pullback_aux add[X] (polarisationLine X),
    rationalChernClass_analytifiedPicardClass_pullback_aux pr₁[X] Ld,
    rationalChernClass_analytifiedPicardClass_pullback_aux pr₂[X] Ld, hLd, map_neg, map_neg]
  rw [show LefschetzOneOne.rationalChernClass (Over.mk X.f)
      (LefschetzOneOne.StageTwo.analytifiedPicardClass (Over.mk X.f) (polarisationLine X)) =
        polarisationClass X from rfl]
  abel

/-- `(p₁ ≫ u) · (p₂ ≫ v) = (u × v) ≫ m` in the group of morphisms `X ×_ℂ X ⟶ X`
(`RelativeGroupLaw.mul_natural`). -/
private theorem mul_eq_lift_comp_add {g d n : ℕ} (X : PolarisedAbelianScheme g d n ℂ)
    (u v : Over.mk X.f ⟶ Over.mk X.f)
    (hw : lift[X, u, v] ≫ (pullback.fst X.f X.f ≫ X.f) = pullback.fst X.f X.f ≫ X.f) :
    letI := X.L.grpObjOverMk
    (pr₁[X] ≫ u) * (pr₂[X] ≫ v) =
      (Over.homMk lift[X, u, v] hw : Over.mk (pullback.fst X.f X.f ≫ X.f) ⟶
        Over.mk (pullback.fst X.f X.f ≫ X.f)) ≫ add[X] := by
  letI := X.L.grpObjOverMk
  apply (GoodReductionJacobian.overHomEquivSchemeHomOver (Over.mk (pullback.fst X.f X.f ≫ X.f)) X.f).injective
  rw [GoodReductionJacobian.RelativeGroupLaw.overHomEquivSchemeHomOver_mul]
  refine Eq.trans ?_ (X.L.mul_natural (pullback.fst X.f X.f ≫ X.f) (pullback.fst X.f X.f ≫ X.f)
    lift[X, u, v] hw ⟨pullback.fst X.f X.f, rfl⟩
    ⟨pullback.snd X.f X.f, pullback.condition.symm⟩).symm
  congr 1
  · exact Subtype.ext (pullback.lift_fst _ _ _).symm
  · exact Subtype.ext (pullback.lift_snd _ _ _).symm

/-- The cup of two degree-one classes as `cupMulti 2` (`cupMulti_succ`, `cupMulti_zero`, `cup_one`). -/
private theorem cupMulti_two_eq {Z : Over (Spec (CommRingCat.of ℂ))} [IsIntegral Z.left]
    [Smooth Z.hom] [IsProjective Z.hom] (cp : CupProduct Z) (a b : HQ Z 1) :
    cp.cupMulti 2 ![a, b] = cp.cup (rfl : 1 + 1 = 2) a b := by
  rw [CupProduct.cupMulti_succ cp 1 rfl, CupProduct.cupMulti_succ cp 0 rfl, CupProduct.cupMulti_zero]
  exact congrArg (cp.cup _ a) (cp.cup_one b)

/-- The degree-two class `∑ xₖ ∪ yₖ` of the 2-vector `∑ xₖ ∧ yₖ`. -/
private theorem polarisationClass_eq_sum_cup {g d n : ℕ} (X : PolarisedAbelianScheme g d n ℂ)
    {r : ℕ} (x y : Fin r → HQ (Over.mk X.f) 1)
    (hxy : letI := X.L.grpObjOverMk
      polarizationVec (torusCohomology_cupProductOf (Over.mk X.f)) (polarisationClass X) =
        ∑ k, exteriorPower.ιMulti ℚ 2 ![x k, y k]) :
    haveI : IsIntegral X.A := FLTComplexAdapters.isIntegral_left X
    haveI : IsProjective X.f := FLTComplexAdapters.isProjective_hom X
    haveI : Smooth X.f := X.bundle.smooth
    polarisationClass X = ∑ k, (cupProductOf (Over.mk X.f)).cup (rfl : 1 + 1 = 2) (x k) (y k) := by
  haveI : IsIntegral X.A := FLTComplexAdapters.isIntegral_left X
  haveI : IsProjective X.f := FLTComplexAdapters.isProjective_hom X
  haveI : Smooth X.f := X.bundle.smooth
  letI := X.L.grpObjOverMk
  have h := congrArg ((cupProductOf (Over.mk X.f)).cupWedgeMap 2) hxy
  rw [cupWedgeMap_polarizationVec, map_sum] at h
  rw [h]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [CupProduct.cupWedgeMap_ιMulti, cupMulti_two_eq]

/-- The Künneth algebra: for `c = ∑ xₖ ∪ yₖ`, `(p₁u · p₂v)^* c - (p₁u)^* c - (p₂v)^* c` is
`∑ p₁^*u^*xₖ ∪ p₂^*v^*yₖ - p₁^*u^*yₖ ∪ p₂^*v^*xₖ` (`spec_homPullback_mul`, `cup_comm_one`). -/
private theorem homPullback_mul_sub_eq_sum {A P : Over (Spec (CommRingCat.of ℂ))}
    [IsIntegral A.left] [Smooth A.hom] [IsProjective A.hom] [GrpObj A]
    [IsIntegral P.left] [Smooth P.hom] [IsProjective P.hom] [GrpObj P]
    (p₁ p₂ : P ⟶ A) (u v : A ⟶ A) {r : ℕ} (x y : Fin r → HQ A 1) (c : HQ A 2)
    (hc : c = ∑ k, (cupProductOf A).cup (rfl : 1 + 1 = 2) (x k) (y k)) :
    homPullback ((p₁ ≫ u) * (p₂ ≫ v)) 2 c - homPullback (p₁ ≫ u) 2 c -
        homPullback (p₂ ≫ v) 2 c =
      ∑ k, ((cupProductOf P).cup (rfl : 1 + 1 = 2) (homPullback p₁ 1 (homPullback u 1 (x k)))
          (homPullback p₂ 1 (homPullback v 1 (y k))) -
        (cupProductOf P).cup (rfl : 1 + 1 = 2) (homPullback p₁ 1 (homPullback u 1 (y k)))
          (homPullback p₂ 1 (homPullback v 1 (x k)))) := by
  subst hc
  simp only [map_sum, spec_homPullback_cup, spec_homPullback_mul, spec_homPullback_comp,
    LinearMap.add_apply, LinearMap.comp_apply, map_add]
  rw [← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [CupProduct.cup_comm_one (cupProductOf P) rfl (homPullback p₁ 1 (homPullback u 1 (y k)))
    (homPullback p₂ 1 (homPullback v 1 (x k)))]
  abel

set_option maxRecDepth 4096 in
/-- The naturality input for the Mumford line along an endomorphism `φ` of `X ×_ℂ X`. -/
private theorem productLineClass_mumfordPullbackLine_lift {g d n : ℕ}
    (X : PolarisedAbelianScheme g d n ℂ) (u v : Over.mk X.f ⟶ Over.mk X.f)
    (hw : lift[X, u, v] ≫ (pullback.fst X.f X.f ≫ X.f) = pullback.fst X.f X.f ≫ X.f) :
    haveI : IsIntegral X.A := FLTComplexAdapters.isIntegral_left X
    haveI : IsProjective X.f := FLTComplexAdapters.isProjective_hom X
    haveI : Smooth X.f := X.bundle.smooth
    haveI : IsIntegral (Over.mk (pullback.fst X.f X.f ≫ X.f)).left :=
      isIntegral_pullback_of_isAlgClosed ℂ X.A X.A X.f X.f
    haveI : Smooth (Over.mk (pullback.fst X.f X.f ≫ X.f)).hom :=
      (inferInstance : Smooth (pullback.fst X.f X.f ≫ X.f))
    haveI : IsProjective (Over.mk (pullback.fst X.f X.f ≫ X.f)).hom :=
      spec_g3c_isProjective_pullback X.f X.f
    productLineClass X (WeilAnalyticGeneratorFieldInputsProofs.mumfordPullbackLine X lift[X, u, v]) =
      homPullback (Over.homMk lift[X, u, v] hw : Over.mk (pullback.fst X.f X.f ≫ X.f) ⟶
        Over.mk (pullback.fst X.f X.f ≫ X.f)) 2 (productLineClass X (mumfordLine X)) := by
  haveI : IsIntegral X.A := FLTComplexAdapters.isIntegral_left X
  haveI : IsProjective X.f := FLTComplexAdapters.isProjective_hom X
  haveI : Smooth X.f := X.bundle.smooth
  haveI : IsIntegral (Over.mk (pullback.fst X.f X.f ≫ X.f)).left :=
    isIntegral_pullback_of_isAlgClosed ℂ X.A X.A X.f X.f
  haveI : Smooth (Over.mk (pullback.fst X.f X.f ≫ X.f)).hom :=
    (inferInstance : Smooth (pullback.fst X.f X.f ≫ X.f))
  haveI : IsProjective (Over.mk (pullback.fst X.f X.f ≫ X.f)).hom :=
    spec_g3c_isProjective_pullback X.f X.f
  unfold productLineClass
  exact rationalChernClass_analytifiedPicardClass_pullback_aux
    (Over.homMk lift[X, u, v] hw : Over.mk (pullback.fst X.f X.f ≫ X.f) ⟶
      Over.mk (pullback.fst X.f X.f ≫ X.f)) (mumfordLine X)

/-- Statement: the Künneth class of the Mumford bundle pulled back along `u × v`. -/
theorem productLineClass_mumfordPullbackLine_eq_sum_aux {g d n : ℕ}
    (X : PolarisedAbelianScheme g d n ℂ) (u v : Over.mk X.f ⟶ Over.mk X.f) {r : ℕ}
    (x y : Fin r → HQ (Over.mk X.f) 1)
    (hxy : letI := X.L.grpObjOverMk
      polarizationVec (torusCohomology_cupProductOf (Over.mk X.f)) (polarisationClass X) =
        ∑ k, exteriorPower.ιMulti ℚ 2 ![x k, y k]) :
    haveI : IsIntegral X.A := FLTComplexAdapters.isIntegral_left X
    haveI : IsProjective X.f := FLTComplexAdapters.isProjective_hom X
    haveI : Smooth X.f := X.bundle.smooth
    haveI : IsIntegral (Over.mk (pullback.fst X.f X.f ≫ X.f)).left :=
      isIntegral_pullback_of_isAlgClosed ℂ X.A X.A X.f X.f
    haveI : Smooth (Over.mk (pullback.fst X.f X.f ≫ X.f)).hom :=
      (inferInstance : Smooth (pullback.fst X.f X.f ≫ X.f))
    haveI : IsProjective (Over.mk (pullback.fst X.f X.f ≫ X.f)).hom :=
      spec_g3c_isProjective_pullback X.f X.f
    productLineClass X (WeilAnalyticGeneratorFieldInputsProofs.mumfordPullbackLine X
      (pullback.lift (pullback.fst X.f X.f ≫ u.left) (pullback.snd X.f X.f ≫ v.left) (by
        have hu : u.left ≫ X.f = X.f := Over.w u
        have hv : v.left ≫ X.f = X.f := Over.w v
        rw [Category.assoc, Category.assoc, hu, hv]
        exact pullback.condition))) =
      ∑ k, (cup₁₁[X] (homPullback pr₁[X] 1 (homPullback u 1 (x k)))
          (homPullback pr₂[X] 1 (homPullback v 1 (y k))) -
        cup₁₁[X] (homPullback pr₁[X] 1 (homPullback u 1 (y k)))
          (homPullback pr₂[X] 1 (homPullback v 1 (x k)))) := by
  haveI : IsIntegral X.A := FLTComplexAdapters.isIntegral_left X
  haveI : IsProjective X.f := FLTComplexAdapters.isProjective_hom X
  haveI : Smooth X.f := X.bundle.smooth
  haveI : IsIntegral (Over.mk (pullback.fst X.f X.f ≫ X.f)).left :=
    isIntegral_pullback_of_isAlgClosed ℂ X.A X.A X.f X.f
  haveI : Smooth (Over.mk (pullback.fst X.f X.f ≫ X.f)).hom :=
    (inferInstance : Smooth (pullback.fst X.f X.f ≫ X.f))
  haveI : IsProjective (Over.mk (pullback.fst X.f X.f ≫ X.f)).hom :=
    spec_g3c_isProjective_pullback X.f X.f
  letI := X.L.grpObjOverMk
  have hw : lift[X, u, v] ≫ (pullback.fst X.f X.f ≫ X.f) = pullback.fst X.f X.f ≫ X.f := by
    have hu : u.left ≫ X.f = X.f := Over.w u
    rw [← Category.assoc, pullback.lift_fst, Category.assoc, hu]
  let φ : Over.mk (pullback.fst X.f X.f ≫ X.f) ⟶ Over.mk (pullback.fst X.f X.f ≫ X.f) :=
    Over.homMk lift[X, u, v] hw
  have h₁ := productLineClass_mumfordPullbackLine_lift X u v hw
  have hcomp : ∀ (f : Over.mk (pullback.fst X.f X.f ≫ X.f) ⟶ Over.mk X.f) (z : HQ (Over.mk X.f) 2),
      homPullback φ 2 (homPullback f 2 z) = homPullback (φ ≫ f) 2 z := fun f z ↦ by
    rw [spec_homPullback_comp, LinearMap.comp_apply]
  have hp₁ : φ ≫ pr₁[X] = pr₁[X] ≫ u := Over.OverMorphism.ext (pullback.lift_fst _ _ _)
  have hp₂ : φ ≫ pr₂[X] = pr₂[X] ≫ v := Over.OverMorphism.ext (pullback.lift_snd _ _ _)
  rw [h₁, productLineClass_mumfordLine X, map_sub, map_sub, hcomp, hcomp, hcomp, hp₁, hp₂,
    ← mul_eq_lift_comp_add X u v hw]
  letI : GrpObj (Over.mk (pullback.fst X.f X.f ≫ X.f)) :=
    inferInstanceAs (GrpObj (MonoidalCategory.tensorObj (Over.mk X.f) (Over.mk X.f)))
  set_option maxRecDepth 4096 in
  refine homPullback_mul_sub_eq_sum (A := Over.mk X.f) (P := Over.mk (pullback.fst X.f X.f ≫ X.f))
    pr₁[X] pr₂[X] u v x y (polarisationClass X) ?_
  set_option maxRecDepth 4096 in
  exact polarisationClass_eq_sum_cup X x y hxy

section TranslationInvariance

open MonoidalCategory CartesianMonoidalCategory
open LefschetzOneOne LefschetzOneOne.StageTwo ThetaAmpleComparison

/-- The translation `(a, b) ↦ (a, τ + b)` of `X ×_ℂ X` in `Over (Spec ℂ)`. -/
private noncomputable def translateSndOver {g d n : ℕ} (X : PolarisedAbelianScheme g d n ℂ)
    (τ : NeronModelInfra.SchemeHomOver (𝟙 (Spec (CommRingCat.of ℂ))) X.f) :
    Over.mk (pullback.fst X.f X.f ≫ X.f) ⟶ Over.mk (pullback.fst X.f X.f ≫ X.f) :=
  Over.homMk (pullback.map X.f X.f X.f X.f (𝟙 X.A) (ComplexRosatiUnits.translate X τ)
    (𝟙 (Spec (CommRingCat.of ℂ))) (by simp)
    (by rw [Category.comp_id, ComplexRosatiUnits.translate_over]))
    (by simp)

/-- The same translation as a morphism of the tensor square `Over.mk X.f ⊗ Over.mk X.f`. -/
private noncomputable def translateSndTensor {g d n : ℕ} (X : PolarisedAbelianScheme g d n ℂ)
    (τ : NeronModelInfra.SchemeHomOver (𝟙 (Spec (CommRingCat.of ℂ))) X.f) :
    Over.mk X.f ⊗ Over.mk X.f ⟶ Over.mk X.f ⊗ Over.mk X.f :=
  Over.homMk (pullback.map X.f X.f X.f X.f (𝟙 X.A) (ComplexRosatiUnits.translate X τ)
    (𝟙 (Spec (CommRingCat.of ℂ))) (by simp)
    (by rw [Category.comp_id, ComplexRosatiUnits.translate_over]))
    (by simp)

/-- S3: on complex points of `X ×_ℂ X`, the translation `(a, b) ↦ (a, τ + b)` is
left multiplication by the point `(0, τ)` (`ComplexRosatiTranslateTools.pointMap_translate` on the
second factor; the projections are monoid morphisms). -/
private theorem translateSnd_point_eq_mul {g d n : ℕ} (X : PolarisedAbelianScheme g d n ℂ)
    (τ : NeronModelInfra.SchemeHomOver (𝟙 (Spec (CommRingCat.of ℂ))) X.f)
    (p : Over.mk (𝟙 (Spec (CommRingCat.of ℂ))) ⟶ Over.mk X.f ⊗ Over.mk X.f) :
    letI := X.L.grpObjOverMk
    p ≫ translateSndTensor X τ =
      lift 1 ((GoodReductionJacobian.overHomEquivSchemeHomOver
        (Over.mk (𝟙 (Spec (CommRingCat.of ℂ)))) X.f).symm τ) * p := by
  letI := X.L.grpObjOverMk
  apply CartesianMonoidalCategory.hom_ext
  · rw [MonObj.mul_comp, lift_fst, one_mul, Category.assoc]
    congr 1
    ext
    simp [translateSndTensor]
  · rw [MonObj.mul_comp, lift_snd, Category.assoc]
    have h : translateSndTensor X τ ≫
        snd (Over.mk X.f) (Over.mk X.f) = snd (Over.mk X.f) (Over.mk X.f) ≫
          Over.homMk (U := Over.mk X.f) (V := Over.mk X.f) (ComplexRosatiUnits.translate X τ)
            (ComplexRosatiUnits.translate_over X τ) := by
      ext
      simp [translateSndTensor]
    rw [h, ← Category.assoc]
    exact ComplexRosatiTranslateTools.pointMap_translate X τ _

/-- Statement: a line on `X ×_ℂ X` with rational class `0` is isomorphic to its pull-back along the
translation `(a, b) ↦ (a, τ + b)`. The last step uses
`CocycleCoboundaryIsoSteps.nonempty_analytify_iso_of_cocycleCoordinates_coboundary`. -/
theorem nonempty_pullback_translateSnd_iso_of_productLineClass_eq_zero_aux {g d n : ℕ}
    (X : PolarisedAbelianScheme g d n ℂ) (Q : Curves.Picard.LineBundles.Line (pullback X.f X.f))
    (hQ : productLineClass X Q = 0)
    (τ : NeronModelInfra.SchemeHomOver (𝟙 (Spec (CommRingCat.of ℂ))) X.f) :
    Nonempty ((Scheme.Modules.pullback (pullback.map X.f X.f X.f X.f (𝟙 X.A)
      (ComplexRosatiUnits.translate X τ) (𝟙 (Spec (CommRingCat.of ℂ))) (by simp)
      (by rw [Category.comp_id, ComplexRosatiUnits.translate_over]))).obj Q.module ≅ Q.module) := by
  haveI : IsIntegral X.A := FLTComplexAdapters.isIntegral_left X
  haveI : IsProjective X.f := FLTComplexAdapters.isProjective_hom X
  haveI : Smooth X.f := X.bundle.smooth
  haveI : IsIntegral (Over.mk (pullback.fst X.f X.f ≫ X.f)).left :=
    isIntegral_pullback_of_isAlgClosed ℂ X.A X.A X.f X.f
  haveI : Smooth (Over.mk (pullback.fst X.f X.f ≫ X.f)).hom :=
    (inferInstance : Smooth (pullback.fst X.f X.f ≫ X.f))
  haveI : IsProjective (Over.mk (pullback.fst X.f X.f ≫ X.f)).hom :=
    spec_g3c_isProjective_pullback X.f X.f
  obtain ⟨r, hr⟩ : ∃ r, SmoothOfRelativeDimension r X.f :=
    ⟨_, SmoothOfRelativeDimension.of_isIntegral (X := X.A) (f := X.f)⟩
  haveI := hr
  haveI : SmoothOfRelativeDimension (r + r) (Over.mk (pullback.fst X.f X.f ≫ X.f)).hom :=
    (inferInstance : SmoothOfRelativeDimension (r + r) (pullback.fst X.f X.f ≫ X.f))
  letI := X.L.grpObjOverMk
  haveI : IsCommMonObj (Over.mk X.f) := X.L.isCommMonObj_grpObjOverMk_iff_mul_comm.2 X.comm
  letI : GrpObj (Over.mk (pullback.fst X.f X.f ≫ X.f)) :=
    inferInstanceAs (GrpObj (Over.mk X.f ⊗ Over.mk X.f))
  haveI : IsCommMonObj (Over.mk (pullback.fst X.f X.f ≫ X.f)) :=
    inferInstanceAs (IsCommMonObj (Over.mk X.f ⊗ Over.mk X.f))
  -- S1: the integral class of `Q` vanishes.
  have hint := Program.G34Native.G34PaperHmwcContinuity.G34PaperHmwcB4ChernProofs.integralChernClass_zero_of_rationalChernClass_zero
    (Over.mk (pullback.fst X.f X.f ≫ X.f)) (r + r)
    (analytifiedPicardClass (Over.mk (pullback.fst X.f X.f ≫ X.f)) Q) hQ
  rw [← framePicardMap_analytification (Over.mk (pullback.fst X.f X.f ≫ X.f)) Q
    (AnalyticPullback.analytifiedLine (Over.mk (pullback.fst X.f X.f ≫ X.f)) Q) ⟨Iso.refl _⟩] at hint
  -- S2: constant unitary factors `χ` for `Q`.
  obtain ⟨χ, hχ1, ⟨hχ⟩⟩ :=
    FlatLineCoordinates.exists_unitaryFlatCocycleCoordinates_of_integralChernClass_eq_zero
      (Over.mk (pullback.fst X.f X.f ≫ X.f)) Q
      (markedUniformization (Over.mk (pullback.fst X.f X.f ≫ X.f))) hint
  -- S3: the translation lifts to `z ↦ z + c` on the cover.
  obtain ⟨c, hc⟩ := (markedUniformization (Over.mk (pullback.fst X.f X.f ≫ X.f))).surjective_cover
    (lift (1 : Over.mk (𝟙 (Spec (CommRingCat.of ℂ))) ⟶ Over.mk X.f)
      ((GoodReductionJacobian.overHomEquivSchemeHomOver
        (Over.mk (𝟙 (Spec (CommRingCat.of ℂ)))) X.f).symm τ) :
      Over.mk (𝟙 (Spec (CommRingCat.of ℂ))) ⟶ Over.mk X.f ⊗ Over.mk X.f)
  have hφ : ∀ z, Point.map (translateSndOver X τ)
      ((markedUniformization (Over.mk (pullback.fst X.f X.f ≫ X.f))).cover z) =
        (markedUniformization (Over.mk (pullback.fst X.f X.f ≫ X.f))).cover (z + c) := by
    intro z
    have h1 := FLTMarkedRepProofs.markedUniformization_cover_add
      (Over.mk (pullback.fst X.f X.f ≫ X.f)) c z
    rw [hc] at h1
    rw [add_comm]
    exact (translateSnd_point_eq_mul X τ _).trans h1.symm
  -- S4: coordinates of the translate and a coboundary to `χ`.
  have hQinv : Scheme.Modules.IsInvertible Q.module :=
    ⟨fun y ↦ by
      obtain ⟨U, hy, ⟨e⟩⟩ := Q.trivial y
      exact ⟨U, hy, ⟨((Scheme.Modules.restrictFunctorIsoPullback U.ι).app _).symm ≪≫ e⟩⟩⟩
  have hQinv' := hQinv.pullback (translateSndOver X τ).left
  obtain ⟨e', he', he0', ⟨h'⟩⟩ := ComplexRosatiCocycleSteps.exists_hasCocycleCoordinates
    (markedUniformization (Over.mk (pullback.fst X.f X.f ≫ X.f))) hQinv'
  obtain ⟨f, hf, hf0, hrel⟩ := ComplexRosatiCocycleSteps.exists_pullback_ratio
    (markedUniformization (Over.mk (pullback.fst X.f X.f ≫ X.f))) (translateSndOver X τ)
    LinearMap.id c (AddMonoidHom.id _) hφ (fun _ ↦ rfl) hQinv (e := fun l _ ↦ χ l) (e' := e')
    (fun _ ↦ differentiable_const _)
    (fun l _ h ↦ by
      have h1 := hχ1 l
      rw [show χ l = 0 from h, norm_zero] at h1
      exact zero_ne_one h1)
    he' he0' hχ h'
  -- S5: the two lines are analytically isomorphic.
  obtain ⟨eA⟩ := CocycleCoboundaryIsoSteps.nonempty_analytify_iso_of_cocycleCoordinates_coboundary
    (markedUniformization (Over.mk (pullback.fst X.f X.f ≫ X.f))) hQinv hQinv' hχ h' f hf hf0 hrel
  -- S6: GAGA.
  obtain ⟨eQ, -⟩ := Library.Analytic.exists_algebraicLineIso_of_analyticIso
    Library.Analytic.GAGALineCompletion.gagaLineGlobalSectionSurjectivity
    (Over.mk (pullback.fst X.f X.f ≫ X.f)) Q
    (Curves.Picard.LineBundles.Line.pullback (translateSndOver X τ).left Q) eA
  exact ⟨eQ.symm⟩

end TranslationInvariance

/-- The origin followed by the translation by `τ` is `τ` (`mul_natural`, `mul_one`). -/
private theorem one_comp_translate {g d n : ℕ} (X : PolarisedAbelianScheme g d n ℂ)
    (τ : NeronModelInfra.SchemeHomOver (𝟙 (Spec (CommRingCat.of ℂ))) X.f) :
    (X.L.one (𝟙 (Spec (CommRingCat.of ℂ)))).1 ≫ ComplexRosatiUnits.translate X τ = τ.1 := by
  have h1 : (X.L.one (𝟙 (Spec (CommRingCat.of ℂ)))).1 ≫ X.f = 𝟙 _ := (X.L.one _).2
  have hc : τ.1 ≫ X.f = (X.L.one (𝟙 (Spec (CommRingCat.of ℂ)))).1 ≫ X.f := by rw [τ.2, h1]
  have hψ : pullback.lift τ.1 (X.L.one (𝟙 (Spec (CommRingCat.of ℂ)))).1 hc ≫
      (pullback.fst X.f X.f ≫ X.f) = 𝟙 _ := by
    rw [pullback.lift_fst_assoc, τ.2]
  have hlift : ∀ w, (X.L.one (𝟙 (Spec (CommRingCat.of ℂ)))).1 ≫
      pullback.lift (X.f ≫ τ.1) (𝟙 X.A) w =
        pullback.lift τ.1 (X.L.one (𝟙 (Spec (CommRingCat.of ℂ)))).1 hc := fun w ↦
    pullback.hom_ext
      (by rw [Category.assoc, pullback.lift_fst, pullback.lift_fst, ← Category.assoc, h1,
        Category.id_comp])
      (by rw [Category.assoc, pullback.lift_snd, pullback.lift_snd, Category.comp_id])
  have hnat := congrArg Subtype.val (X.L.mul_natural (pullback.fst X.f X.f ≫ X.f) (𝟙 _)
    (pullback.lift τ.1 (X.L.one (𝟙 (Spec (CommRingCat.of ℂ)))).1 hc) hψ
    ⟨pullback.fst X.f X.f, rfl⟩ ⟨pullback.snd X.f X.f, pullback.condition.symm⟩)
  unfold ComplexRosatiUnits.translate
  rw [← Category.assoc, hlift]
  refine hnat.trans (Eq.trans ?_ (congrArg Subtype.val (X.L.mul_one _ τ)))
  congr 2
  · exact Subtype.ext (pullback.lift_fst _ _ _)
  · exact Subtype.ext (pullback.lift_snd _ _ _)

/-- The slice `X × τ` is the slice `X × 0` followed by the translation `(a, b) ↦ (a, τ + b)`. -/
private theorem sliceAt_eq_sliceAt_one_comp_translateSnd {g d n : ℕ}
    (X : PolarisedAbelianScheme g d n ℂ)
    (τ : NeronModelInfra.SchemeHomOver (𝟙 (Spec (CommRingCat.of ℂ))) X.f) :
    Polarisation.sliceAt X.f τ =
      Polarisation.sliceAt X.f (X.L.one (𝟙 (Spec (CommRingCat.of ℂ)))) ≫
        pullback.map X.f X.f X.f X.f (𝟙 X.A) (ComplexRosatiUnits.translate X τ)
          (𝟙 (Spec (CommRingCat.of ℂ))) (by simp)
          (by rw [Category.comp_id, ComplexRosatiUnits.translate_over]) := by
  refine pullback.hom_ext ?_ ?_
  · simp [Polarisation.sliceAt]
  · simp [Polarisation.sliceAt, one_comp_translate]

/-- Proof (I3-c): a line on `X ×_ℂ X` with rational class `0` has the same restriction to
every slice `X × τ` as to `X × 0`. -/
theorem nonempty_sliceAt_iso_of_productLineClass_eq_zero_aux {g d n : ℕ}
    (X : PolarisedAbelianScheme g d n ℂ) (Q : Curves.Picard.LineBundles.Line (pullback X.f X.f))
    (hQ : productLineClass X Q = 0)
    (τ : NeronModelInfra.SchemeHomOver (𝟙 (Spec (CommRingCat.of ℂ))) X.f) :
    Nonempty ((Scheme.Modules.pullback (Polarisation.sliceAt X.f τ)).obj Q.module ≅
      (Scheme.Modules.pullback
        (Polarisation.sliceAt X.f (X.L.one (𝟙 (Spec (CommRingCat.of ℂ)))))).obj Q.module) := by
  obtain ⟨e⟩ := nonempty_pullback_translateSnd_iso_of_productLineClass_eq_zero_aux X Q hQ τ
  exact ⟨(Scheme.Modules.pullbackCongr (sliceAt_eq_sliceAt_one_comp_translateSnd X τ)).app Q.module ≪≫
    ((Scheme.Modules.pullbackComp _ _).app Q.module).symm ≪≫ (Scheme.Modules.pullback _).mapIso e⟩

/-- Proof (I3-d): seesaw on `X ×_ℂ X`, global form: a line trivial on every slice `X × τ` and on
the axis `0 × X` is trivial. -/
theorem nonempty_iso_unit_of_forall_sliceAt_of_axisSnd_aux {g d n : ℕ}
    (X : PolarisedAbelianScheme g d n ℂ) (Q : Curves.Picard.LineBundles.Line (pullback X.f X.f))
    (hslice : ∀ τ : NeronModelInfra.SchemeHomOver (𝟙 (Spec (CommRingCat.of ℂ))) X.f,
      Nonempty ((Scheme.Modules.pullback (Polarisation.sliceAt X.f τ)).obj Q.module ≅
        SheafOfModules.unit (pullback X.f (𝟙 (Spec (CommRingCat.of ℂ)))).ringCatSheaf))
    (hsnd : Nonempty ((Scheme.Modules.pullback axisSnd[X]).obj Q.module ≅
      SheafOfModules.unit X.A.ringCatSheaf)) :
    Nonempty (Q.module ≅ SheafOfModules.unit (pullback X.f X.f).ringCatSheaf) := by
  haveI : IsIntegral X.A := FLTComplexAdapters.isIntegral_left X
  haveI : IsProper X.f := X.bundle.proper
  haveI : Smooth X.f := X.bundle.smooth
  have hrig : RelPicard.rigSection X.f X.f (X.L.one (𝟙 (Spec (CommRingCat.of ℂ)))) = axisSnd[X] := by
    have h₁ := congrArg Subtype.val (X.L.one_natural (𝟙 (Spec (CommRingCat.of ℂ))) X.f X.f
      (Category.comp_id X.f))
    refine pullback.hom_ext ?_ ?_
    · rw [RelPicard.rigSection, pullback.lift_fst, pullback.lift_fst]
      exact h₁
    · rw [RelPicard.rigSection, pullback.lift_snd, pullback.lift_snd]
  have hInv : Scheme.Modules.IsInvertible Q.module :=
    ⟨fun y ↦ by
      obtain ⟨U, hy, ⟨e⟩⟩ := Q.trivial y
      exact ⟨U, hy, ⟨((Scheme.Modules.restrictFunctorIsoPullback U.ι).app _).symm ≪≫ e⟩⟩⟩
  let M : RelPicard.RigidifiedLineBundle X.f (X.L.one (𝟙 (Spec (CommRingCat.of ℂ)))) X.f :=
    { L := Q.module
      isInvertible := hInv
      rigidified := by
        rw [hrig]
        exact hsnd }
  refine RelPicard.RigidifiedLineBundle.nonempty_iso_unit_of_forall_pullbackAlong_point ℂ X.f
    (X.L.one (𝟙 (Spec (CommRingCat.of ℂ)))) X.f M fun τ ↦ ?_
  have hmap : RelPicard.baseChangeSnd X.f τ = Polarisation.sliceAt X.f τ :=
    pullback.hom_ext (by simp [RelPicard.baseChangeSnd, Polarisation.sliceAt])
      (by simp [RelPicard.baseChangeSnd, Polarisation.sliceAt])
  change Nonempty ((Scheme.Modules.pullback (RelPicard.baseChangeSnd X.f τ)).obj Q.module ≅ _)
  rw [hmap]
  exact hslice τ

section SeesawAssembly

open MonoidalCategory

/-- A line is an invertible module. -/
private theorem isInvertible_line {Y : Scheme} (L : Curves.Picard.LineBundles.Line Y) :
    Scheme.Modules.IsInvertible L.module :=
  ⟨fun y ↦ by
    obtain ⟨U, hy, ⟨e⟩⟩ := L.trivial y
    exact ⟨U, hy, ⟨((Scheme.Modules.restrictFunctorIsoPullback U.ι).app _).symm ≪≫ e⟩⟩⟩

/-- An invertible module as a line. -/
private def lineOfIsInvertible {Y : Scheme} (M : Y.Modules) (hM : Scheme.Modules.IsInvertible M) :
    Curves.Picard.LineBundles.Line Y where
  module := M
  trivial y := by
    obtain ⟨W, hy, ⟨e⟩⟩ := hM.exists_trivialization y
    exact ⟨W, hy, ⟨(Scheme.Modules.restrictFunctorIsoPullback W.ι).app _ ≪≫ e⟩⟩

/-- `N ⊗ N'^∨` is trivial along any `φ` along which `N` and `N'` agree
(`pullbackTensorObjIso`, `IsInvertible.pullback_dual_monoidalV2`, `IsInvertible.dual_monoidalV2`). -/
private theorem nonempty_pullback_tensor_dual_iso_unit {Y W : Scheme} (φ : W ⟶ Y)
    {M M' : Y.Modules} (hM : Scheme.Modules.IsInvertible M) (hM' : Scheme.Modules.IsInvertible M')
    (e : (Scheme.Modules.pullback φ).obj M ≅ (Scheme.Modules.pullback φ).obj M') :
    Nonempty ((Scheme.Modules.pullback φ).obj (M ⊗ Scheme.Modules.dual M') ≅ 𝟙_ W.Modules) := by
  obtain ⟨d⟩ := Scheme.Modules.IsInvertible.pullback_dual_monoidalV2 φ hM'
  obtain ⟨-, ⟨u⟩⟩ := Scheme.Modules.IsInvertible.dual_monoidalV2 (hM.pullback φ)
  exact ⟨Scheme.Modules.pullbackTensorObjIso φ _ _ ≪≫
    whiskerLeftIso _ (d ≪≫ Scheme.Modules.dualMapIso e.symm) ≪≫ u⟩

/-- The slice of `X ×_ℂ X` at the origin is the axis `x ↦ (x, 0)` after `X ×_ℂ Spec ℂ ⟶ X`
(`RelativeGroupLaw.one_natural`). -/
private theorem sliceAt_one_eq {g d n : ℕ} (X : PolarisedAbelianScheme g d n ℂ) :
    Polarisation.sliceAt X.f (X.L.one (𝟙 (Spec (CommRingCat.of ℂ)))) =
      pullback.fst X.f (𝟙 (Spec (CommRingCat.of ℂ))) ≫ axisFst[X] := by
  have h₁ := congrArg Subtype.val (X.L.one_natural (𝟙 (Spec (CommRingCat.of ℂ)))
    (pullback.fst X.f (𝟙 _) ≫ X.f) (pullback.snd X.f (𝟙 _)) pullback.condition.symm)
  have h₂ := congrArg Subtype.val (X.L.one_natural X.f (pullback.fst X.f (𝟙 _) ≫ X.f)
    (pullback.fst X.f (𝟙 _)) rfl)
  refine pullback.hom_ext ?_ ?_
  · simp [Polarisation.sliceAt]
  · rw [Polarisation.sliceAt, pullback.lift_snd, Category.assoc, pullback.lift_snd]
    exact h₁.trans h₂.symm

/-- The seesaw step I3 from the constant-slice input (I3-c) and the global seesaw (I3-d), applied
to `Q = N ⊗ N'^∨`. -/
private theorem nonempty_iso_of_productLineClass_eq_of_inputs {g d n : ℕ}
    (X : PolarisedAbelianScheme g d n ℂ)
    (N N' : Curves.Picard.LineBundles.Line (pullback X.f X.f))
    (hfst : Nonempty ((Scheme.Modules.pullback axisFst[X]).obj N.module ≅
      (Scheme.Modules.pullback axisFst[X]).obj N'.module))
    (hsnd : Nonempty ((Scheme.Modules.pullback axisSnd[X]).obj N.module ≅
      (Scheme.Modules.pullback axisSnd[X]).obj N'.module))
    (h : productLineClass X N = productLineClass X N') :
    Nonempty (N.module ≅ N'.module) := by
  haveI : IsIntegral X.A := FLTComplexAdapters.isIntegral_left X
  haveI : IsProjective X.f := FLTComplexAdapters.isProjective_hom X
  haveI : Smooth X.f := X.bundle.smooth
  haveI : IsIntegral (Over.mk (pullback.fst X.f X.f ≫ X.f)).left :=
    isIntegral_pullback_of_isAlgClosed ℂ X.A X.A X.f X.f
  haveI : Smooth (Over.mk (pullback.fst X.f X.f ≫ X.f)).hom :=
    (inferInstance : Smooth (pullback.fst X.f X.f ≫ X.f))
  haveI : IsProjective (Over.mk (pullback.fst X.f X.f ≫ X.f)).hom :=
    spec_g3c_isProjective_pullback X.f X.f
  have hN := isInvertible_line N
  have hN' := isInvertible_line N'
  obtain ⟨hD, ⟨eD⟩⟩ := Scheme.Modules.IsInvertible.dual_monoidalV2 hN'
  let D := lineOfIsInvertible (Scheme.Modules.dual N'.module) hD
  let Q := lineOfIsInvertible (N.module ⊗ D.module)
    (Scheme.Modules.IsInvertible.tensor_monoidalV2 hN hD)
  have hQ : productLineClass X Q = 0 := by
    unfold productLineClass at h ⊢
    rw [chernClass_eq_add_of_iso_tensor (Z := Over.mk (pullback.fst X.f X.f ≫ X.f)) N D Q
        (Iso.refl _),
      chernClass_eq_neg_of_iso_unit (Z := Over.mk (pullback.fst X.f X.f ≫ X.f)) N' D eD, h,
      add_neg_cancel]
  have h₀ : Nonempty ((Scheme.Modules.pullback
      (Polarisation.sliceAt X.f (X.L.one (𝟙 (Spec (CommRingCat.of ℂ)))))).obj Q.module ≅
      SheafOfModules.unit (pullback X.f (𝟙 (Spec (CommRingCat.of ℂ)))).ringCatSheaf) := by
    obtain ⟨e⟩ := hfst
    rw [sliceAt_one_eq]
    exact nonempty_pullback_tensor_dual_iso_unit
      (pullback.fst X.f (𝟙 (Spec (CommRingCat.of ℂ))) ≫ axisFst[X]) hN hN'
      (((Scheme.Modules.pullbackComp (pullback.fst X.f (𝟙 (Spec (CommRingCat.of ℂ))))
          axisFst[X]).app N.module).symm ≪≫
        (Scheme.Modules.pullback (pullback.fst X.f (𝟙 (Spec (CommRingCat.of ℂ))))).mapIso e ≪≫
        (Scheme.Modules.pullbackComp (pullback.fst X.f (𝟙 (Spec (CommRingCat.of ℂ))))
          axisFst[X]).app N'.module)
  obtain ⟨eQ⟩ := nonempty_iso_unit_of_forall_sliceAt_of_axisSnd_aux X Q
    (fun τ ↦ (nonempty_sliceAt_iso_of_productLineClass_eq_zero_aux X Q hQ τ).elim fun e ↦
      h₀.elim fun e₀ ↦ ⟨e ≪≫ e₀⟩)
    (hsnd.elim fun e ↦ nonempty_pullback_tensor_dual_iso_unit _ hN hN' e)
  exact ⟨(ρ_ N.module).symm ≪≫ whiskerLeftIso N.module ((β_ _ _) ≪≫ eD).symm ≪≫
    (α_ _ _ _).symm ≪≫ whiskerRightIso eQ N'.module ≪≫ λ_ N'.module⟩

end SeesawAssembly

/-- Statement: seesaw on `X ×_ℂ X` with `NS` torsion-free. -/
theorem nonempty_iso_of_productLineClass_eq_aux {g d n : ℕ} (X : PolarisedAbelianScheme g d n ℂ)
    (N N' : Curves.Picard.LineBundles.Line (pullback X.f X.f))
    (hfst : Nonempty ((Scheme.Modules.pullback axisFst[X]).obj N.module ≅
      (Scheme.Modules.pullback axisFst[X]).obj N'.module))
    (hsnd : Nonempty ((Scheme.Modules.pullback axisSnd[X]).obj N.module ≅
      (Scheme.Modules.pullback axisSnd[X]).obj N'.module))
    (h : productLineClass X N = productLineClass X N') :
    Nonempty (N.module ≅ N'.module) := by
  exact nonempty_iso_of_productLineClass_eq_of_inputs X N N' hfst hsnd h

end HodgeLean.Foundations.Library.Families.WeilAnalyticGeneratorClassInputsProofs
