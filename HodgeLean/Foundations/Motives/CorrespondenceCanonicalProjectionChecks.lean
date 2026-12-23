module

public import HodgeLean.Foundations.Motives.CorrespondenceCanonicalSupportedTraceDegree
public import HodgeLean.Foundations.Motives.CorrespondencePrimeDeRhamComparison
public import HodgeLean.Foundations.Motives.CorrespondenceSingularCupComparisonInverse
public import HodgeLean.Foundations.Motives.CorrespondenceCanonicalSlantZeroChecks

@[expose] public section

/-! # Actual supported projection trace of a curve-point representative

The scale mutation doubles the constructed supported output before evaluation.
-/
noncomputable section
open CategoryTheory AlgebraicGeometry AlgebraicGeometry.ComplexPoint TopologicalSpace Classical
open AlgebraicTopology.Singular HodgeLean.RealDefs HodgeLean.Adapters
open HodgeLean.Foundations.Singular
namespace HodgeLean.Foundations.Motives
set_option maxHeartbeats 400000
set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.isDefEq.respectTransparency.types false

/-- A normalized curve-point representative, pulled to its product with a point,
has supported canonical projection trace of scalar one. Doubling its actual
supported output changes that scalar.
Source: Fulton, Intersection Theory, §7.1; Hatcher, Algebraic Topology, §3.2. -/
theorem canonical_prime_projection_local_degree_aux_scale_mutation
    (X : Over (Spec ↧ℂ)) [IsIntegral X.left] [Smooth X.hom] [IsProjective X.hom]
    (hX : dim X.left = 1) (z : X.left) (hz : Order.coheight z = 1) :
    let S := a3b4_cycleSupport X.hom (Function.locallyFinsuppWithin.single z (1 : ℚ))
    let T : Set (ComplexPoint X × PUnit) := Prod.fst ⁻¹' S
    let F : TopPair.ofSubset (X := TopCat.of (ComplexPoint X × PUnit)) Tᶜ ⟶
        TopPair.ofSubset (X := TopCat.of (ComplexPoint X)) Sᶜ :=
      TopPair.ofSubsetHom (productFirst (TopCat.of (ComplexPoint X)) (TopCat.of PUnit))
        (by intro y hy; exact hy)
    ∃ β : RelativeCohomology ℚ
        (TopPair.ofSubset (X := TopCat.of (ComplexPoint X)) Sᶜ) 2,
      a3b4_IsCycleClass X.hom (Function.locallyFinsuppWithin.single z (1 : ℚ)) 1 β ∧
      let α := canonicalSupportedProductTraceDegree X 1 hX (by omega) (TopCat.of PUnit)
        T Set.univ (by intro a ha; trivial) 0 2 (by omega)
        (relativeCohomologyMap ℚ 2 F β)
      let ev := (pointCohomologyZeroEquiv (R := ℚ)).toLinearMap.comp
        (relativeCohomologyToAbsolute ℚ
          (TopPair.ofSubset (X := TopCat.of PUnit) (Set.univ : Set PUnit)ᶜ) 0)
      ev α = 1 ∧ ev ((2 : ℚ) • α) ≠ 1 := by
  dsimp only
  obtain ⟨β, hβ, _⟩ := normalized_prime_deRham_representative X 1 z hz
  refine ⟨β, hβ, ?_⟩
  have habs : relativeCohomologyToAbsolute ℚ
      (TopPair.ofSubset (X := TopCat.of (ComplexPoint X))
        (a3b4_cycleSupport X.hom (Function.locallyFinsuppWithin.single z (1 : ℚ)))ᶜ) 2 β =
      cupComparison X 2 (cycleComponentSheafClass X z hz) := by
    let (U : Opens (ComplexPoint X)) : ParacompactSpace U := openParacompactSpace X U
    apply (spec_singularToFieldCohomology_bijective ℚ X 2).injective
    rw [singularToFieldCohomology_cupComparison]
    have h := normalized_prime_absolute_field_comparison X 1 z hz β hβ
    exact h
  dsimp only [LinearMap.comp_apply, LinearEquiv.coe_coe]
  have ht := canonicalAbsoluteProductSlantZero_projection_cup X 1 hX (by omega)
    (TopCat.of PUnit) (cycleComponentSheafClass X z hz)
    (HodgeLean.Foundations.Singular.unit (R := ℚ) (TopCat.of PUnit))
  rw [cohomologyMap_unit, cup_one, trace_point_normalization X 1 hX z hz, one_smul] at ht
  have he : pointCohomologyZeroEquiv (R := ℚ)
      (relativeCohomologyToAbsolute ℚ
        (TopPair.ofSubset (X := TopCat.of PUnit) (Set.univ : Set PUnit)ᶜ) 0
        (canonicalSupportedProductTraceDegree X 1 hX (by omega) (TopCat.of PUnit)
          (Prod.fst ⁻¹' a3b4_cycleSupport X.hom
            (Function.locallyFinsuppWithin.single z (1 : ℚ))) Set.univ
          (by intro a ha; trivial) 0 2 (by omega)
          (relativeCohomologyMap ℚ 2
            (TopPair.ofSubsetHom (productFirst (TopCat.of (ComplexPoint X)) (TopCat.of PUnit))
              (by intro y hy; exact hy)) β))) = 1 := by
    change pointCohomologyZeroEquiv (R := ℚ)
      (relativeCohomologyToAbsolute ℚ
        (TopPair.ofSubset (X := TopCat.of PUnit) (Set.univ : Set PUnit)ᶜ) 0 (canonicalSupportedProductTraceZero
        X 1 hX (by omega) _ _ _ _ _)) = 1
    rw [canonicalSupportedProductTraceZero_toAbsolute, relativeCohomologyToAbsolute_map, habs]
    change pointCohomologyZeroEquiv (R := ℚ)
      (canonicalAbsoluteProductSlantZero X 1 hX (by omega) (TopCat.of PUnit)
        (cohomologyMap ℚ 2 (productFirst (TopCat.of (ComplexPoint X)) (TopCat.of PUnit))
          (cupComparison X 2 (cycleComponentSheafClass X z hz)))) = 1
    rw [ht]
    simpa only [one_smul] using pointCohomologyZeroEquiv_smul_unit (R := ℚ) (1 : ℚ)
  refine ⟨he, ?_⟩
  rw [map_smul, map_smul]
  erw [he]
  norm_num

example := canonical_prime_projection_local_degree_aux_scale_mutation

end HodgeLean.Foundations.Motives
