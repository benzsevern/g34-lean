module

public import HodgeLean.Foundations.Motives.CorrespondenceAbsoluteCrossCupEvaluationZero
public import HodgeLean.Foundations.Motives.CorrespondenceAbsoluteSlantZero

@[expose] public section

/-! # Actual absolute slant on original selected-degree projection cups
-/
noncomputable section
open CategoryTheory AlgebraicTopology.Singular AlgebraicTopology.Simplicial
open HodgeLean.Foundations.Singular
namespace HodgeLean.Foundations.Motives
set_option maxHeartbeats 400000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

/-- Actual absolute slant of an original selected-degree ordered projection cup
is the original first-factor evaluation times the original second-factor class.
Source: Hatcher, Algebraic Topology, §3.2, slant and cross products. -/
theorem absoluteSlantZero_projection_cup (X Y : TopCat.{0}) (p : ℕ)
    (hd : Even (p + 1)) (c : (rationalChains X).X (p + 1))
    (hc : ((rationalChains X).d (p + 1) p).hom c = 0)
    (φ : Cocycle ℚ (TopCat.toSSet.obj X) (p + 1))
    (ψ : Cocycle ℚ (TopCat.toSSet.obj Y) 0) :
    absoluteSlantZero X Y p hd c hc
      (cup (TopCat.of (X × Y)) rfl
        (cohomologyMap ℚ (p + 1) (productFirst X Y) (cohomologyClass X (p + 1) φ))
        (cohomologyMap ℚ 0 (productSecond X Y) (cohomologyClass Y 0 ψ))) =
      φ.1 c • cohomologyClass Y 0 ψ := by
  apply (cohomologyEquivDualHomology ℚ Y 0).injective
  ext w
  obtain ⟨v, rfl⟩ := ((rationalChains Y).sc 0).moduleCatHomologyClass_surjective w
  rw [absoluteSlantZero_evaluation,
    absoluteCrossHomologyZero_projection_cup_evaluation]
  have hψ := congrArg (fun l => l (((rationalChains Y).sc 0).moduleCatHomologyClass v))
    (cohomologyEvaluation_shortCochain Y 0
      (((rationalChains Y).sc 0).linearDual.moduleCatHomologyClass
        (singularDualCycle Y 0 ψ)))
  have hv := ShortComplex.linearDualHomologyEquiv_class_apply_class
    ((rationalChains Y).sc 0) (singularDualCycle Y 0 ψ) v
  have he : cohomologyEquivDualHomology ℚ Y 0 (cohomologyClass Y 0 ψ)
      (((rationalChains Y).sc 0).moduleCatHomologyClass v) = ψ.1 v.1 := hψ.trans hv
  simp only [map_smul, LinearMap.smul_apply, he, smul_eq_mul]

end HodgeLean.Foundations.Motives
