module

public import HodgeLean.Foundations.Motives.CorrespondenceAbsoluteCrossCupEvaluation
public import HodgeLean.Foundations.Motives.CorrespondenceAbsoluteSlantCohomology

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
theorem absoluteSlantPositive_projection_cup (X Y : TopCat.{0}) (d q : ℕ)
    (hd : Even d) (hpos : 0 < d) (c : (rationalChains X).X d)
    (hc : ((rationalChains X).d d (d - 1)).hom c = 0)
    (φ : Cocycle ℚ (TopCat.toSSet.obj X) d)
    (ψ : Cocycle ℚ (TopCat.toSSet.obj Y) (q + 1)) :
    absoluteSlantPositive X Y d q hd hpos c hc
      (cup (TopCat.of (X × Y)) rfl
        (cohomologyMap ℚ d (productFirst X Y) (cohomologyClass X d φ))
        (cohomologyMap ℚ (q + 1) (productSecond X Y) (cohomologyClass Y (q + 1) ψ))) =
      φ.1 c • cohomologyClass Y (q + 1) ψ := by
  apply (cohomologyEquivDualHomology ℚ Y (q + 1)).injective
  ext w
  obtain ⟨v, rfl⟩ := ((rationalChains Y).sc (q + 1)).moduleCatHomologyClass_surjective w
  rw [absoluteSlantPositive_evaluation,
    absoluteCrossHomologyPositive_projection_cup_evaluation]
  have hψ := congrArg (fun l => l (((rationalChains Y).sc (q + 1)).moduleCatHomologyClass v))
    (cohomologyEvaluation_shortCochain Y (q + 1)
      (((rationalChains Y).sc (q + 1)).linearDual.moduleCatHomologyClass
        (singularDualCycle Y (q + 1) ψ)))
  have hv := ShortComplex.linearDualHomologyEquiv_class_apply_class
    ((rationalChains Y).sc (q + 1)) (singularDualCycle Y (q + 1) ψ) v
  have he : cohomologyEquivDualHomology ℚ Y (q + 1) (cohomologyClass Y (q + 1) ψ)
      (((rationalChains Y).sc (q + 1)).moduleCatHomologyClass v) = ψ.1 v.1 := hψ.trans hv
  simp only [map_smul, LinearMap.smul_apply, he, smul_eq_mul]

end HodgeLean.Foundations.Motives
