module

public import HodgeLean.Foundations.Motives.CorrespondenceCanonicalPointRelativeEvaluation
public import HodgeLean.Foundations.Motives.CorrespondencePDPort.Foundations.QuotientDuality.LocalOrientationNaturality
public import HodgeLean.RealDefs.PointClassConstant

@[expose] public section

/-! # Actual absolute point coclasses and local evaluation
-/
noncomputable section
open CategoryTheory AlgebraicGeometry AlgebraicGeometry.ComplexPoint TopologicalSpace
open AlgebraicTopology.Singular HodgeLean.RealDefs HodgeLean.Foundations.QuotientDuality
namespace HodgeLean.Foundations.Motives
set_option maxHeartbeats 400000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

/-- Forget the support of the original normalized point coclass, retaining
the literal universal-neighbourhood comparison.
Source: Hatcher, Algebraic Topology, §3.1, relative cohomology. -/
def absolutePointCoclass (X : Over (Spec ↧ℂ)) (d : ℕ)
    [SmoothOfRelativeDimension d X.hom] [IsProjective X.hom] (y : ComplexPoint X) :
    Cohomology ℚ (TopCat.of (ComplexPoint X)) (2 * d) :=
  cohomologyMap ℚ (2 * d)
    (TopCat.ofHom ⟨(Homeomorph.Set.univ (ComplexPoint X)).symm,
      (Homeomorph.Set.univ (ComplexPoint X)).symm.continuous⟩)
    (relativeCohomologyToAbsolute ℚ
      (neighborhoodSupportComplementPair Set.univ (Set.univ : Set (ComplexPoint X)))
      (2 * d) (pointCoclassPullback X d y))

/-- Evaluation of the original absolute point coclass is evaluation of the
original local coclass on the actual point localization of the ambient cycle.
Source: Hatcher, Algebraic Topology, §3.1, evaluation naturality. -/
theorem absolutePointCoclass_evaluation (X : Over (Spec ↧ℂ)) (d : ℕ)
    [SmoothOfRelativeDimension d X.hom] [IsProjective X.hom]
    (y : ComplexPoint X) (w : Homology ℚ (TopCat.of (ComplexPoint X)) (2 * d)) :
    cohomologyEquivDualHomology ℚ (TopCat.of (ComplexPoint X)) (2 * d)
      (absolutePointCoclass X d y) w =
        analyticPointLocalCoclassDual X d y
          (localOrientation (TopCat.of (ComplexPoint X)) (2 * d) w y) := by
  let P := neighborhoodSupportComplementPair
    (Set.univ : Set (ComplexPoint X)) (Set.univ : Set (ComplexPoint X))
  let g := (ambientToFullPairMap X).hom.right
  let r := (relativeHomologyProjection ℚ P (2 * d)).hom (homologyMap ℚ (2 * d) g w)
  have h₀ : cohomologyEquivDualHomology ℚ (TopCat.of (ComplexPoint X)) (2 * d)
      (absolutePointCoclass X d y) w =
      relativeCohomologyEquivDualHomology ℚ P (2 * d) (pointCoclassPullback X d y) r := by
    exact (cohomologyEquivDualHomology_cohomologyMap ℚ (2 * d) g
      (relativeCohomologyToAbsolute ℚ P (2 * d) (pointCoclassPullback X d y)) w).trans
        (cohomologyEquivDualHomology_relativeCohomologyToAbsolute ℚ P (2 * d)
          (pointCoclassPullback X d y) (homologyMap ℚ (2 * d) g w))
  have h₁ := relativeCohomologyEquivDualHomology_relativeCohomologyMap ℚ (2 * d)
    (fullToPointPairMap X y) (analyticPointLocalCoclass X d y) r
  refine h₀.trans (h₁.trans ?_)
  have hn := HodgeLean.Foundations.QuotientDuality.relativeHomologyProjection_map (2 * d) (ambientToFullPairMap X) w
  change relativeHomologyMap ℚ (2 * d) (ambientToFullPairMap X) _ = r at hn
  have hf : ambientToFullPairMap X ≫ fullToPointPairMap X y =
      supportInclusionPairMap (TopCat.of (ComplexPoint X))
        (Set.singleton_subset_iff.mpr (Opens.mem_top y)) := by
    rw [fullToPointPairMap_eq, ← Category.assoc, ambientToFullPairMap_comp, Category.id_comp]
  have hs := LinearMap.congr_fun (relativeHomologyMap_comp ℚ (2 * d)
    (ambientToFullPairMap X) (fullToPointPairMap X y))
      ((relativeHomologyProjection ℚ (TopPair.ofSubset (X := TopCat.of (ComplexPoint X))
        (Set.univ : Set (ComplexPoint X))ᶜ) (2 * d)).hom w)
  rw [hf] at hs
  have hp := HodgeLean.Foundations.QuotientDuality.relativeHomologyProjection_map (2 * d)
    (supportInclusionPairMap (TopCat.of (ComplexPoint X))
      (Set.singleton_subset_iff.mpr (Opens.mem_top y))) w
  change _ = localOrientation (TopCat.of (ComplexPoint X)) (2 * d)
    (homologyMap ℚ (2 * d) (𝟙 (TopCat.of (ComplexPoint X))) w) y at hp
  rw [homologyMap_id] at hp
  exact congrArg (analyticPointLocalCoclassDual X d y)
    ((congrArg (relativeHomologyMap ℚ (2 * d) (fullToPointPairMap X y)) hn).symm.trans
      (hs.symm.trans hp))

#print axioms absolutePointCoclass
#print axioms absolutePointCoclass_evaluation
end HodgeLean.Foundations.Motives
