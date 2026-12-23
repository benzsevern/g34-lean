module

public import HodgeLean.Foundations.Motives.CorrespondenceChartCanonicalCapInjectivity
public import HodgeLean.Foundations.Motives.CorrespondenceAmbientChartCap
public import HodgeLean.Adapters.NormalConeB4aClassUniqueBoundary

@[expose] public section

/-! # Detection of original supported classes by their actual chart caps
-/
noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicGeometry.ComplexPoint TopologicalSpace
open AlgebraicTopology.Singular HodgeLean.RealDefs HodgeLean.Adapters
open HodgeLean.Foundations.Analytic
namespace HodgeLean.Foundations.Motives
set_option maxHeartbeats 400000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true

/-- Equal actual normal-chart caps off a higher-codimension algebraic boundary
detect equality of the original supported cohomology classes.
Source: Fulton, Intersection Theory, §19.1; Hatcher, §3.3, local Thom duality. -/
theorem supported_class_eq_of_chart_caps (X : Over (Spec ↧ℂ))
    [IsIntegral X.left] [Smooth X.hom] [IsProjective X.hom]
    (γ : AlgebraicCycle X.left ℚ) (p r : ℕ) (hX : dim X.left = p + r)
    (hc : ∀ ξ ∈ γ.support, (p : ℕ∞) ≤ Order.coheight ξ)
    (B : Closeds X.left) (hBS : B ≤ a3b4a_classAlgebraicSupport X.hom γ)
    (hcB : ∀ z ∈ B, ((p + 1 : ℕ) : ℕ∞) ≤ Order.coheight z)
    (α β : RelativeCohomology ℚ
      (TopPair.ofSubset (X := TopCat.of (ComplexPoint X)) (a3b4_cycleSupport X.hom γ)ᶜ) (2 * p))
    (hcaps : ∀ (x : ComplexPoint X) (hxS : x ∈ a3b4_cycleSupport X.hom γ),
      x.underlying ∉ B →
      ∃ (e : OpenPartialHomeomorph (ComplexPoint X) ((Fin r → ℂ) × (Fin p → ℂ)))
        (hx : x ∈ e.source)
        (hS : ∀ y ∈ e.source, y ∈ a3b4_cycleSupport X.hom γ ↔ (e y).2 = 0),
        a3b4_IsHolChart X.hom e ∧
        let W := flattenedSupportNeighborhood (Fin r → ℂ) p e x hx
        let L := ambientChartCanonicalCapLinear X p r hX e x hx ((hS x hx).mp hxS)
          (a3b4_cycleSupport X.hom γ) hS W
          (flattenedSupportNeighborhood_subset_source (Fin r → ℂ) p e x hx) W.isOpen
          (mem_flattenedSupportNeighborhood (Fin r → ℂ) p e x hx)
        L α = L β) : α = β := by
  letI : T2Space (ComplexPoint X) := f4_t2Space X
  letI (V : Opens (ComplexPoint X)) : ParacompactSpace V := openParacompactSpace X V
  let T := TopCat.of (ComplexPoint X)
  let S : Closeds T := ⟨a3b4_cycleSupport X.hom γ, a3b4a_classSupport_isClosed X.hom γ⟩
  let U : Opens T := (B.preimage (ComplexPoint.continuous_underlying_to_zariski X)).compl
  have hH (j : ℕ) (hj : j < 2 * p) : IsZero
      ((U.isOpenEmbedding.sheafPullback AddCommGrpCat).obj
        (supportRelativeCohomologySheaf T S j)) :=
    (U.isOpenEmbedding.sheafPullback AddCommGrpCat).map_isZero
      (a3b4a_classSheaf_purity_vanishing X.hom (a3b4a_classAlgebraicSupport X.hom γ) p
        (a3b4a_classAlgebraicSupport_coheight X.hom γ p hc) j hj)
  apply sub_eq_zero.mp
  apply (a3b4a_classCycle_restriction_bijective_of_boundary_codimension X.hom γ p B hBS hcB).1
  rw [map_zero]
  apply ccm5_relativeGerms_injective_of_lowerVanishing T S U (2 * p) hH
  funext x
  dsimp only
  have hzero : supportRelativeCohomologyGerm T S (2 * p) U x.1 x.2 0 = 0 := by
    simp only [supportRelativeCohomologyGerm, map_zero]
  rw [hzero]
  by_cases hxS : x.1 ∈ S
  · obtain ⟨e, hx, hS, he, hcap⟩ := hcaps x.1 hxS x.2
    let W := flattenedSupportNeighborhood (Fin r → ℂ) p e x.1 hx
    have hloc : relativeCohomologyMap ℚ (2 * p)
        (a3b4_neighborhoodPairMap (M := T) W (S : Set T)) α =
        relativeCohomologyMap ℚ (2 * p)
          (a3b4_neighborhoodPairMap (M := T) W (S : Set T)) β := by
      apply (chartCanonicalNormalCapLinear_flattened_injective X p r hX e x.1 hx
        ((hS x.1 hx).mp hxS) (a3b4_cycleSupport X.hom γ) hS he)
      exact hcap
    have hW : relativeCohomologyMap ℚ (2 * p)
        (a3b4_neighborhoodPairMap (M := T) W (S : Set T)) (α - β) = 0 := by
      rw [map_sub, hloc, sub_self]
    let V : Opens T := W ⊓ U
    have hxV : x.1 ∈ V := ⟨mem_flattenedSupportNeighborhood (Fin r → ℂ) p e x.1 hx, x.2⟩
    have hV : relativeCohomologyMap ℚ (2 * p)
        (a3b4_neighborhoodPairMap (M := T) V (S : Set T)) (α - β) = 0 := by
      rw [← a3b4a_classLocal_restriction_comp (S : Set T)
        (show (V : Set T) ⊆ W from fun _ h => h.1) (2 * p) (α - β), hW, map_zero]
    rw [← supportRelativeCohomologyGerm_restrict T S (2 * p)
      (show V ≤ U from inf_le_right) x.1 hxV]
    have hr := (a3b4a_classLocal_restriction_comp (S : Set T)
      (show (V : Set T) ⊆ U from fun _ h => h.2) (2 * p) (α - β)).trans hV
    exact (congrArg (supportRelativeCohomologyGerm T S (2 * p) V x.1 hxV) hr).trans
      (by simp only [supportRelativeCohomologyGerm, map_zero])
  · exact supportRelativeCohomologyGerm_eq_zero_of_not_mem T S (2 * p)
      S.isClosed U x.1 x.2 hxS _

end HodgeLean.Foundations.Motives
