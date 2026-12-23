module

public import HodgeLean.Foundations.Motives.CorrespondenceSupportedCycles
public import HodgeLean.Foundations.Motives.CorrespondenceSupportedCycleSums
public import HodgeLean.Adapters.NormalConeB4aClassCycleExtension

@[expose] public section

/-! # Germs after enlargement of cycle supports
-/

noncomputable section
open CategoryTheory AlgebraicGeometry AlgebraicGeometry.ComplexPoint
open AlgebraicTopology.Singular TopologicalSpace
open HodgeLean.Adapters HodgeLean.RealDefs
open HodgeLean.Foundations.Analytic
namespace HodgeLean.Foundations.Motives
set_option maxHeartbeats 400000
set_option maxRecDepth 4000
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

/-- A class enlarged from a support has zero germ outside its original support. -/
theorem enlarged_support_germ_eq_zero
    (X : Over (Spec ↧ℂ)) [IsIntegral X.left] [Smooth X.hom] [IsProjective X.hom]
    {S T : Closeds (ComplexPoint X)} (h : S ≤ T) (n : ℕ)
    (a : ComplexPoint X) (ha : a ∉ S)
    (u : RelativeCohomology ℚ (neighborhoodSupportComplementPair
      ((⊤ : Opens (ComplexPoint X)) : Set (ComplexPoint X)) S) n) :
    supportRelativeCohomologyGerm (TopCat.of (ComplexPoint X)) T n ⊤ a (by trivial)
      (relativeCohomologyMap ℚ n (neighborhoodSupportEnlargePairMap
        ((⊤ : Opens (ComplexPoint X)) : Set (ComplexPoint X))
        (SetLike.coe_subset_coe.mpr h)) u) = 0 := by
  let W : Opens (ComplexPoint X) := S.compl
  have haW : a ∈ W := ha
  have hW : W ≤ ⊤ := le_top
  rw [← supportRelativeCohomologyGerm_restrict (TopCat.of (ComplexPoint X))
    (T : Set (ComplexPoint X)) n hW a haW]
  have hcomp :
      neighborhoodSupportInclusionPairMap (show (W : Set (ComplexPoint X)) ⊆
        (⊤ : Opens (ComplexPoint X)) from hW) (T : Set (ComplexPoint X)) ≫
        neighborhoodSupportEnlargePairMap _ (SetLike.coe_subset_coe.mpr h) =
      neighborhoodSupportEnlargePairMap (W : Set (ComplexPoint X))
        (SetLike.coe_subset_coe.mpr h) ≫
        neighborhoodSupportInclusionPairMap (show (W : Set (ComplexPoint X)) ⊆
          (⊤ : Opens (ComplexPoint X)) from hW) (S : Set (ComplexPoint X)) := by
    apply MorphismProperty.Arrow.Hom.ext <;> rfl
  rw [← LinearMap.comp_apply, ← relativeCohomologyMap_comp, hcomp,
    relativeCohomologyMap_comp, LinearMap.comp_apply]
  let := neighborhoodSupportRelativeCohomology_subsingleton
    (TopCat.of (ComplexPoint X)) (S : Set (ComplexPoint X)) n W (fun _ hy => hy)
  have hz : relativeCohomologyMap ℚ n
      (neighborhoodSupportInclusionPairMap (show (W : Set (ComplexPoint X)) ⊆
        (⊤ : Opens (ComplexPoint X)) from hW) (S : Set (ComplexPoint X)))
      u = 0 := Subsingleton.elim _ _
  rw [hz, map_zero]
  simp only [supportRelativeCohomologyGerm, map_zero]

/-- Cycle-supported classes are determined by germs away from an algebraic
boundary of strictly larger codimension. -/
theorem cycle_supported_eq_of_germs_off_boundary
    (X : Over (Spec ↧ℂ)) [IsIntegral X.left] [Smooth X.hom] [IsProjective X.hom]
    (γ : AlgebraicCycle X.left ℚ) (c : ℕ)
    (hc : ∀ ξ ∈ γ.support, (c : ℕ∞) ≤ Order.coheight ξ)
    (B : Closeds X.left) (hBS : B ≤ a3b4a_classAlgebraicSupport X.hom γ)
    (hcB : ∀ z ∈ B, ((c + 1 : ℕ) : ℕ∞) ≤ Order.coheight z)
    (β β' : RelativeCohomology ℚ (neighborhoodSupportComplementPair
      (Set.univ : Set (ComplexPoint X)) (rationalCycleClosedSupport X γ)) (2 * c))
    (hβ : ∀ a ∈ rationalCycleClosedSupport X γ, a.underlying ∉ B →
      supportRelativeCohomologyGerm (TopCat.of (ComplexPoint X))
        (rationalCycleClosedSupport X γ) (2 * c) ⊤ a (by trivial) β =
      supportRelativeCohomologyGerm (TopCat.of (ComplexPoint X))
        (rationalCycleClosedSupport X γ) (2 * c) ⊤ a (by trivial) β') : β = β' := by
  let T := TopCat.of (ComplexPoint X)
  letI : T2Space (ComplexPoint X) := f4_t2Space X
  letI (V : Opens T) : ParacompactSpace V := openParacompactSpace X V
  let S : Closeds T := rationalCycleClosedSupport X γ
  let B' : Closeds T := B.preimage (continuous_underlying_to_zariski X)
  let U := B'.compl
  have hB'S : B' ≤ S := fun a ha => hBS ha
  have hz (j : ℕ) (hj : j ∈ ({2 * c, 2 * c + 1} : Finset ℕ)) :
      CategoryTheory.Limits.IsZero (RelativeCohomology ℚ
        (neighborhoodSupportComplementPair (Set.univ : Set T) B') j) :=
    a3b4a_classRelative_purity_vanishing X.hom B (c + 1) hcB ⊤ j (by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hj
      omega)
  apply (a3b4a_classRelative_restriction_bijective_of_boundary_vanishing
    T S B' hB'S (2 * c) hz).1
  have hH (j : ℕ) (hj : j < 2 * c) : CategoryTheory.Limits.IsZero
      ((U.isOpenEmbedding.sheafPullback AddCommGrpCat).obj
        (supportRelativeCohomologySheaf T S j)) :=
    (U.isOpenEmbedding.sheafPullback AddCommGrpCat).map_isZero
      (a3b4a_classSheaf_purity_vanishing X.hom (a3b4a_classAlgebraicSupport X.hom γ) c
        (a3b4a_classAlgebraicSupport_coheight X.hom γ c hc) j hj)
  apply ccm5_relativeGerms_injective_of_lowerVanishing T S U (2 * c) hH
  funext a
  dsimp only
  have hr := supportRelativeCohomologyGerm_restrict T S (2 * c)
    (U := U) (V := ⊤) (show U ≤ ⊤ from le_top) a.1 a.2 β
  have hr' := supportRelativeCohomologyGerm_restrict T S (2 * c)
    (U := U) (V := ⊤) (show U ≤ ⊤ from le_top) a.1 a.2 β'
  refine hr.trans (Eq.trans ?_ hr'.symm)
  by_cases haS : a.1 ∈ S
  · exact hβ a.1 haS a.2
  · rw [supportRelativeCohomologyGerm_eq_zero_of_not_mem T S (2 * c)
      S.isClosed ⊤ a.1 (by trivial) haS β,
      supportRelativeCohomologyGerm_eq_zero_of_not_mem T S (2 * c)
      S.isClosed ⊤ a.1 (by trivial) haS β']

end HodgeLean.Foundations.Motives
