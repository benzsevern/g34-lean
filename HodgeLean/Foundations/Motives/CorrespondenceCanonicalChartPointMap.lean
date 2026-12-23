module

public import HodgeLean.Foundations.Motives.CorrespondenceCanonicalAnalyticChartOrientation
public import HodgeLean.RealDefs.Port.AlgebraicTopology.LocalHomology.ChartPointClassNormalization
public import HodgeLean.RealDefs.Port.AlgebraicTopology.LocalHomology.ChartFundamentalClassGenerator
public import Other.AlgebraicTopology.LocalHomology.PairExcision

@[expose] public section

/-! # The exact canonical top cycle in centered point coordinates
-/
noncomputable section
open CategoryTheory AlgebraicGeometry AlgebraicGeometry.ComplexPoint TopologicalSpace
open AlgebraicTopology.Singular HodgeLean.RealDefs HodgeLean.Adapters
open HodgeLean.Foundations.QuotientDuality
open scoped Manifold ContDiff
namespace HodgeLean.Foundations.Motives
set_option maxHeartbeats 400000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

/-- Actual inverse point excision followed by centered analytic coordinates
sends the original canonical top cycle to the standard complex local class.
Source: Hatcher, Algebraic Topology, §§2.2 and 3.3; Borel--Haefliger (1961), §2. -/
theorem canonicalTopCycle_centered_chart_point_map (X : Over (Spec ↧ℂ))
    [IsIntegral X.left] [Smooth X.hom] [IsProjective X.hom]
    (n : ℕ) [SmoothOfRelativeDimension n X.hom] (hX : dim X.left = n)
    (e : OpenPartialHomeomorph (ComplexPoint X) (Fin n → ℂ))
    (he : ContMDiffOn 𝓘(ℂ, Fin n → ℂ) 𝓘(ℂ, Fin n → ℂ) ω e e.source)
    (x : ComplexPoint X) (hx : x ∈ e.source) (he0 : e x = 0)
    (U : Set (ComplexPoint X)) (hU : IsOpen U) (hxU : x ∈ U) (hUe : U ⊆ e.source)
    (F : neighborhoodPointComplementPair U x ⟶ puncturedPair ℂ n)
    (hF : ∀ y : U, F.hom.right y = e y) :
    relativeHomologyMap ℚ (2 * n) F
      ((neighborhoodPointComplementRelativeHomologyIso U x hU hxU (2 * n)).inv.hom
        (localOrientation (TopCat.of (ComplexPoint X)) (2 * n)
          (canonicalTopCycle X n hX) x)) = standardComplexLocalClass ℚ n := by
  let E := e.restrOpen U hU
  have hxE : x ∈ E.source := ⟨hx, hxU⟩
  have heE : ContMDiffOn 𝓘(ℂ, Fin n → ℂ) 𝓘(ℂ, Fin n → ℂ) ω E E.source :=
    he.mono (fun _ hy => hy.1)
  have hTU : (chartModelEmbedding n E x hxE).target ⊆ U := by
    intro y hy
    exact hy.1.2
  let P : puncturedPair ℂ n ⟶ neighborhoodPointComplementPair U x :=
    (standardComplexChartTargetPairIso n E x hxE).hom ≫
      neighborhoodSupportInclusionPairMap hTU ({x} : Set (ComplexPoint X))
  have hP : P ≫ neighborhoodPointComplementPairMap U x =
      chartModelEmbeddingPair n E x hxE := by
    apply MorphismProperty.Arrow.Hom.ext
    · ext y
      rfl
    · ext y
      rfl
  have hclass : relativeHomologyMap ℚ (2 * n)
      (neighborhoodPointComplementPairMap U x)
      (relativeHomologyMap ℚ (2 * n) P (standardComplexLocalClass ℚ n)) =
      localClassOfChart n E x hxE := by
    rw [← LinearMap.comp_apply, ← relativeHomologyMap_comp, hP]
    rfl
  have hpre :
      (neighborhoodPointComplementRelativeHomologyIso U x hU hxU (2 * n)).inv.hom
        (localOrientation (TopCat.of (ComplexPoint X)) (2 * n)
          (canonicalTopCycle X n hX) x) =
        relativeHomologyMap ℚ (2 * n) P (standardComplexLocalClass ℚ n) := by
    apply (neighborhoodPointComplement_relativeHomologyMap_bijective U x hU hxU (2 * n)).1
    change (neighborhoodPointComplementRelativeHomologyIso U x hU hxU (2 * n)).hom.hom
      ((neighborhoodPointComplementRelativeHomologyIso U x hU hxU (2 * n)).inv.hom _) = _
    have hc : (neighborhoodPointComplementRelativeHomologyIso U x hU hxU (2 * n)).hom.hom
        ((neighborhoodPointComplementRelativeHomologyIso U x hU hxU (2 * n)).inv.hom
          (localOrientation (TopCat.of (ComplexPoint X)) (2 * n)
            (canonicalTopCycle X n hX) x)) =
        localOrientation (TopCat.of (ComplexPoint X)) (2 * n) (canonicalTopCycle X n hX) x :=
      ConcreteCategory.congr_hom
        (Iso.inv_hom_id (neighborhoodPointComplementRelativeHomologyIso U x hU hxU (2 * n))) _
    rw [hc]
    exact (canonicalTopCycle_analytic_chart_orientation X n hX E heE x hxE).trans hclass.symm
  rw [hpre, ← LinearMap.comp_apply, ← relativeHomologyMap_comp]
  let R := OpenPartialHomeomorph.univBall (E x) (chartRadius n E x hxE)
  have hEx : E x = 0 := he0
  have hvalue (v : Fin n → ℂ) :
      F.hom.right (P.hom.right v) = R (v + 0) - R 0 := by
    rw [hF]
    change E (E.symm (R v)) = R (v + 0) - R 0
    have hvR : R v ∈ E.target := by
      apply ball_chartRadius_subset n E x hxE
      rw [← OpenPartialHomeomorph.univBall_target (E x) (chartRadius_pos n E x hxE)]
      exact R.map_source (by simp [R])
    rw [E.right_inv hvR, add_zero]
    change R v = R v - OpenPartialHomeomorph.univBall (E x) _ 0
    rw [OpenPartialHomeomorph.univBall_apply_zero, hEx, sub_zero]
  have hFP : P ≫ F = centeredComplexEmbeddingPair n R
      (continuous_complexUnivBall n (E x) (chartRadius n E x hxE))
      (injective_complexUnivBall n (E x) (chartRadius n E x hxE)) 0 := by
    apply MorphismProperty.Arrow.Hom.ext
    · ext y
      apply Subtype.ext
      exact (ConcreteCategory.congr_hom F.hom.w (P.hom.left y)).trans (hvalue y.val)
    · ext y
      exact hvalue y
  rw [hFP]
  exact centeredComplexUnivBall_preserves_standardComplexLocalClass n (E x)
    (chartRadius n E x hxE) (chartRadius_pos n E x hxE) 0

end HodgeLean.Foundations.Motives
