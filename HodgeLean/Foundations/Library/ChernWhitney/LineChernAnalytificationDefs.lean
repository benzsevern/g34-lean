module

public import HodgeLean.Foundations.Library.ChernWhitney.LineClass
public import HodgeLean.Foundations.LefschetzOneOne.StageTwo.PresentationChernIsomorphism
public import HodgeLean.Foundations.Library.Curves.Picard.LineBundles.PullbackLines
public import HodgeLean.Foundations.Library.Curves.Picard.LineBundles.MatchingSheaf
public import HodgeLean.Adapters.CupProductOf

/-! # The continuous line underlying algebraic frames and its analytic Chern class -/

@[expose] public section

noncomputable section

open AlgebraicGeometry AlgebraicTopology.Singular CategoryTheory
open HodgeLean.Adapters HodgeLean.Foundations.BundleResolution
open HodgeLean.Foundations.Curves.Picard.LineBundles
open HodgeLean.Foundations.LefschetzOneOne HodgeLean.Foundations.LefschetzOneOne.StageTwo

namespace HodgeLean.Foundations.Library.ChernWhitney

/-- The complex line with the given continuous changes of coordinates.
Source: Bott–Tu, *Differential Forms in Algebraic Topology* (1982), §6. -/
def lineOfCore {T I : Type} [TopologicalSpace T]
    (core : VectorBundleCore ℂ T (Fin 1 → ℂ) I) : I1ComplexBundle T 1 where
  fibre := core.Fiber
  addGroup := inferInstance
  module := inferInstance
  fibreTopology := inferInstance
  totalTopology := core.toTopologicalSpace
  fiberBundle := core.fiberBundle
  vectorBundle := core.vectorBundle

/-- The topological first Chern class of the evaluated algebraic frame transitions gives the
rational analytic Chern class on every smooth projective algebraic pullback that factors
through the compact base.
Source: Voisin, *Hodge Theory and Complex Algebraic Geometry I* (2002), §7.1.3, p. 162
(checked against source). -/
def LineChernAnalytification {T : Type} [TopologicalSpace T] [CompactSpace T] [T2Space T]
    {Z : Over (Spec ↧ℂ)} (L : Line Z.left) (a : C(T, ComplexPoint Z)) : Prop :=
  ∃ (c : Cocycle Z.left) (core : VectorBundleCore ℂ T (Fin 1 → ℂ) c.I),
    Nonempty ((Matching.line c).module ≅ L.module) ∧
    (∀ i, core.baseSet i = {t | (a t).underlying ∈ c.opens i}) ∧
    (∀ i j t, (a t).underlying ∈ c.opens i → (a t).underlying ∈ c.opens j →
      core.coordChange i j t =
        Point.evaluate (c.opens i ⊓ c.opens j)
          (c.value i j _ inf_le_left inf_le_right : Γ(Z.left, c.opens i ⊓ c.opens j)) (a t) •
          ContinuousLinearMap.id ℂ (Fin 1 → ℂ)) ∧
    ∀ (Y : Over (Spec ↧ℂ)) [IsIntegral Y.left] [Smooth Y.hom] [IsProjective Y.hom]
      (f : Y ⟶ Z) (j : C(ComplexPoint Y, T)),
      (∀ y, a (j y) = Point.map f y) →
      cohomologyMap ℚ 2 (TopCat.ofHom j) (lineFirstChern (lineOfCore core)) =
        cupComparison Y 2 (rationalChernClass Y (framePicardMap Y
          (analyticLineClass Y (AnalyticPullback.analytifiedLine Y (L.pullback f.left)))))

#print axioms lineOfCore
#print axioms LineChernAnalytification

end HodgeLean.Foundations.Library.ChernWhitney
