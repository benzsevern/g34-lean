module

public import HodgeLean.RealDefs.Port.AlgebraicTopology.LocalHomology.ChartPointClassNormalization

@[expose] public section

/-! # Point-pair maps for charts with full target -/
noncomputable section
open CategoryTheory AlgebraicTopology.Singular
namespace HodgeLean.Foundations.Motives
set_option maxHeartbeats 400000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

/-- The literal inclusion into a full chart target, retaining its distinguished point. -/
def fullChartTargetPointPair {M : Type} [TopologicalSpace M]
    (d : ℕ) (e : OpenPartialHomeomorph M (Fin d → ℂ)) (x : M)
    (hfull : e.target = Set.univ) (hzero : e x = 0) :
    puncturedPair ℂ d ⟶ neighborhoodPointComplementPair e.target (e x) := by
  let hv (v : Fin d → ℂ) : v ∈ e.target := by rw [hfull]; trivial
  exact TopPair.ofSubsetHom
    (TopCat.ofHom ⟨fun v => ⟨v, hv v⟩, continuous_id.subtype_mk hv⟩) (by
      intro v h
      change v ≠ e x
      rwa [hzero])

/-- The original full-target pair inclusion has the same ambient map as translation to zero. -/
theorem fullChartTargetPointPair_comp {M : Type} [TopologicalSpace M]
    (d : ℕ) (e : OpenPartialHomeomorph M (Fin d → ℂ)) (x : M)
    (hfull : e.target = Set.univ) (hzero : e x = 0) :
    fullChartTargetPointPair d e x hfull hzero ≫ neighborhoodPointComplementPairMap e.target (e x) =
      translationPointComplementPairMap (Fin d → ℂ) (e x) := by
  apply MorphismProperty.Arrow.Hom.ext
  · ext v
    apply Subtype.ext
    change v.1 = v.1 + e x
    rw [hzero, add_zero]
  · ext v
    let w : Fin d → ℂ := v
    change w = w + e x
    rw [hzero, add_zero]

/-- The actual global inverse point-pair map of a centered full-target chart. -/
def fullChartInversePointPair {M : Type} [TopologicalSpace M]
    (d : ℕ) (e : OpenPartialHomeomorph M (Fin d → ℂ)) (x : M)
    (hfull : e.target = Set.univ) (hzero : e x = 0) :
    puncturedPair ℂ d ⟶ pointComplementPair x :=
  fullChartTargetPointPair d e x hfull hzero ≫ chartTargetInverseAtSourcePairMap d e x

/-- A centered chart with full target sends the original standard generator
through its original inverse point-pair map to its exact chart-local class. -/
theorem fullChartInversePointPair_standard {M : Type} [TopologicalSpace M]
    (d : ℕ) (e : OpenPartialHomeomorph M (Fin d → ℂ)) (x : M) (hx : x ∈ e.source)
    (hfull : e.target = Set.univ) (hzero : e x = 0) :
    relativeHomologyMap ℚ (2 * d) (fullChartInversePointPair d e x hfull hzero)
      (standardComplexLocalClass ℚ d) = localClassOfChart d e x hx := by
  exact chartTargetPointPairMap_localClass d e x hx (fullChartTargetPointPair d e x hfull hzero)
    (congrArg (fun a => relativeHomologyMap ℚ (2 * d) a (standardComplexLocalClass ℚ d))
      (fullChartTargetPointPair_comp d e x hfull hzero))

end HodgeLean.Foundations.Motives
