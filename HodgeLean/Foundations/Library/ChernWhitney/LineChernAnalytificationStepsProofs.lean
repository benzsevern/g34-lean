module

public import HodgeLean.Foundations.Library.ChernWhitney.LineChernAnalytificationDefs
import HodgeLean.Foundations.Library.ChernWhitney.LineChernEvaluatedFrameCoreProofs
import HodgeLean.Foundations.Library.ChernWhitney.LineChernExponentialSteps

/-! # A rational Chern class on a compact pullback proofs -/

@[expose] public noncomputable section

open AlgebraicGeometry AlgebraicTopology.Singular CategoryTheory
open HodgeLean.Adapters HodgeLean.Foundations.Curves.Picard.LineBundles
open HodgeLean.Foundations.LefschetzOneOne HodgeLean.Foundations.LefschetzOneOne.StageTwo

namespace HodgeLean.Foundations.Library.ChernWhitney.LineChernAnalytificationStepsProofs

/-- The minus sign in the frame class cancels the minus sign in the exponential boundary. -/
private theorem evaluatedFrameChern_sign
    (Y : Over (Spec ↧ℂ)) [IsIntegral Y.left] [Smooth Y.hom] [IsProjective Y.hom]
    (A : AnalyticLine Y) (F : FrameExtension A) :
    rationalChernClass Y (framePicardMap Y (analyticLineClass Y A)) =
      Sheaf.H.map.{0} ((TopCat.Sheaf.constantFunctor (TopCat.of (ComplexPoint Y))).map
        (AddCommGrpCat.ofHom (Int.castAddHom ℚ))) 2
        (Sheaf.H.δ.{0} (exponentialSequence Y).choose_spec 1 2 rfl F.picardClass) := by
  have hframe : framePicardMap Y (analyticLineClass Y A) = -F.picardClass := by
    change -(Classical.choice (frameExtension_exists_aux A)).picardClass = -F.picardClass
    exact congrArg Neg.neg (frameExtension_class_invariant_aux _ F ⟨Iso.refl _⟩)
  change Sheaf.H.map.{0} ((TopCat.Sheaf.constantFunctor (TopCat.of (ComplexPoint Y))).map
      (AddCommGrpCat.ofHom (Int.castAddHom ℚ))) 2
      (-(Sheaf.H.δ.{0} (exponentialSequence Y).choose_spec 1 2 rfl
        (framePicardMap Y (analyticLineClass Y A)))) = _
  simp only [hframe, map_neg, neg_neg]

/-- Compare the complex Euler class of the evaluated frames with the analytic exponential
Chern class. The sign multiplies the Euler class on the compact base and is fixed before
choosing a smooth projective pullback.
Source: Voisin, *Hodge Theory and Complex Algebraic Geometry I* (2002), §7.1.3, p. 162
(checked against source). -/
private theorem evaluatedFrameChern_pullbacks
    {T : Type} [TopologicalSpace T] [CompactSpace T] [T2Space T]
    {Z : Over (Spec ↧ℂ)} (L : Line Z.left) (a : C(T, ComplexPoint Z))
    (core : VectorBundleCore ℂ T (Fin 1 → ℂ) L.frameCover.cocycle.I)
    (hbase : ∀ i, core.baseSet i = a ⁻¹' Point.overOpen (L.frameCover.cocycle.opens i))
    (htransition : ∀ i j t, core.coordChange i j t =
      Point.evaluate (L.frameCover.cocycle.opens i ⊓ L.frameCover.cocycle.opens j)
        (L.frameCover.cocycle.value i j _ inf_le_left inf_le_right :
          Γ(Z.left, L.frameCover.cocycle.opens i ⊓ L.frameCover.cocycle.opens j)) (a t) •
        ContinuousLinearMap.id ℂ (Fin 1 → ℂ)) :
    ∃ ε : ℚ, (ε = 1 ∨ ε = -1) ∧
      ∀ (Y : Over (Spec ↧ℂ)) [IsIntegral Y.left] [Smooth Y.hom]
        [IsProjective Y.hom] (f : Y ⟶ Z) (j : C(ComplexPoint Y, T)),
        (∀ y, a (j y) = Point.map f y) →
        ε • lineFirstChern (pullbackBundle (lineOfCore core) j) =
          cupComparison Y 2 (rationalChernClass Y (framePicardMap Y
            (analyticLineClass Y (AnalyticPullback.analytifiedLine Y
              (L.pullback f.left))))) := by
  let c := L.frameCover.cocycle
  have pullback_baseSet {Y : Over (Spec ↧ℂ)} (f : Y ⟶ Z) (j : C(ComplexPoint Y, T))
      (hj : ∀ y, a (j y) = Point.map f y) (i : c.I) :
      j ⁻¹' core.baseSet i = Point.overOpen (f.left ⁻¹ᵁ c.opens i) := by
    ext y
    simp only [Set.mem_preimage, hbase i, hj y, Point.mem_overOpen_map_iff, c]
  have pullback_transition {Y : Over (Spec ↧ℂ)} (f : Y ⟶ Z) (j : C(ComplexPoint Y, T))
      (hj : ∀ y, a (j y) = Point.map f y) (i k : c.I) (y : ComplexPoint Y) :
      core.coordChange i k (j y) =
        Point.evaluate (f.left ⁻¹ᵁ (c.opens i ⊓ c.opens k))
          (f.left.app _ (c.value i k _ inf_le_left inf_le_right :
            Γ(Z.left, c.opens i ⊓ c.opens k))) y • ContinuousLinearMap.id ℂ (Fin 1 → ℂ) := by
    rw [htransition i k (j y), hj y, Point.evaluate_map f]
  refine ⟨1, Or.inl rfl, ?_⟩
  intro Y _ _ _ f j hj
  let A := AnalyticPullback.analytifiedLine Y (L.pullback f.left)
  let F : FrameExtension A := Classical.choice (frameExtension_exists_aux A)
  obtain ⟨D, hD⟩ := exists_analyticFrames_of_evaluatedPullback L f j core
    (pullback_baseSet f j hj) (fun i k y _ => pullback_transition f j hj i k y)
  rw [one_smul, evaluatedFrameChern_sign Y A F]
  exact pullbackLineFirstChern_eq_exponentialBoundary Y (lineOfCore core) j D A F hD

theorem exists_rationalChernClass_on_compact_pullback_aux
    {T : Type} [TopologicalSpace T] [CompactSpace T] [T2Space T]
    {Z : Over (Spec ↧ℂ)} (L : Line Z.left) (a : C(T, ComplexPoint Z)) :
    ∃ c : Cohomology ℚ (TopCat.of T) 2,
      ∀ (Y : Over (Spec ↧ℂ)) [IsIntegral Y.left] [Smooth Y.hom]
        [IsProjective Y.hom] (f : Y ⟶ Z) (j : C(ComplexPoint Y, T)),
        (∀ y, a (j y) = Point.map f y) →
        cohomologyMap ℚ 2 (TopCat.ofHom j) c =
          cupComparison Y 2 (rationalChernClass Y (framePicardMap Y
            (analyticLineClass Y (AnalyticPullback.analytifiedLine Y
              (L.pullback f.left))))) := by
  obtain ⟨core, hopen, htransition⟩ :=
    LineChernEvaluatedFrameCoreProofs.exists_evaluatedFrameCore L.frameCover.cocycle a
  obtain ⟨ε, _, hε⟩ := evaluatedFrameChern_pullbacks L a core hopen htransition
  refine ⟨ε • lineFirstChern (lineOfCore core), ?_⟩
  intro Y _ _ _ f j hj
  rw [map_smul, ← lineFirstChern_pullback]
  exact hε Y f j hj

end HodgeLean.Foundations.Library.ChernWhitney.LineChernAnalytificationStepsProofs
