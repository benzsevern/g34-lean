module

public import HodgeLean.Foundations.Motives.CorrespondenceProjectiveRelativeCapSupport
public import HodgeLean.Foundations.Motives.CorrespondenceRationalCycleHomology
public import HodgeLean.Foundations.Motives.CorrespondencePrimeDeRhamComparison
public import HodgeLean.Foundations.Motives.CorrespondenceSingularCupComparisonInverse

@[expose] public section

/-! # Actual component support of the capped prime class
-/
noncomputable section
open CategoryTheory AlgebraicGeometry AlgebraicGeometry.ComplexPoint Classical
open AlgebraicTopology.Singular HodgeLean.RealDefs HodgeLean.Adapters HodgeLean.Foundations
namespace HodgeLean.Foundations.Motives
set_option maxHeartbeats 400000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

/-- The actual capped prime class has a homology representative on its original
reduced component, including components with singular analytic points.
Source: Hatcher, Algebraic Topology, §3.3; Fulton, Intersection Theory, §19.1. -/
theorem primeCappedClass_supported (X : Over (Spec ↧ℂ))
    [IsIntegral X.left] [Smooth X.hom] [IsProjective X.hom]
    (n p r : ℕ) (hX : TopologicalSpace.dim X.left = n) (hpr : p + r = n)
    (z : X.left) (hz : Order.coheight z = p) :
    ∃ y : Homology ℚ (TopCat.of (ComplexPoint
        (Over.mk (cycleComponentι X.left z ≫ X.hom)))) (2 * r),
      homologyMap ℚ (2 * r)
        (TopCat.ofHom (Point.continuousMap (Over.homMk (cycleComponentι X.left z) rfl))) y =
      rationalCycleHomologyClass X n p r hX hpr
        (Function.locallyFinsuppWithin.single z (1 : ℚ)) := by
  let s : Over.mk (cycleComponentι X.left z ≫ X.hom) ⟶ X :=
    Over.homMk (cycleComponentι X.left z) rfl
  letI : IsClosedImmersion s.left := by
    change IsClosedImmersion (cycleComponentι X.left z)
    infer_instance
  obtain ⟨β, hβ, hd⟩ := normalized_prime_deRham_representative X p z hz
  have hb := normalized_prime_absolute_field_comparison X p z hz β hβ
  clear hβ hd
  have hs : a3b4_cycleSupport X.hom (Function.locallyFinsuppWithin.single z (1 : ℚ)) =
      Set.range (Point.map s) :=
    (prime_cycle_analytic_support X z).trans (range_cycleComponentMap X z).symm
  generalize hS : a3b4_cycleSupport X.hom
    (Function.locallyFinsuppWithin.single z (1 : ℚ)) = S at β hb
  have hS' : S = Set.range (Point.map s) := hS.symm.trans hs
  clear hS
  subst S
  have he : cupComparison X (2 * p) (cycleComponentSheafClass X z hz) =
      relativeCohomologyToAbsolute ℚ
        (TopPair.ofSubset (X := TopCat.of (ComplexPoint X)) (Set.range (Point.map s))ᶜ)
        (2 * p) β := by
    let (U : TopologicalSpace.Opens (ComplexPoint X)) : ParacompactSpace U :=
      openParacompactSpace X U
    apply (spec_singularToFieldCohomology_bijective ℚ X (2 * p)).injective
    rw [singularToFieldCohomology_cupComparison]
    exact hb.symm
  let w : Homology ℚ (TopCat.of (ComplexPoint X)) (2 * p + 2 * r) :=
    (eqToIso (congrArg (fun m => Homology ℚ (TopCat.of (ComplexPoint X)) m)
      (show 2 * p + 2 * r = 2 * n by omega).symm)).hom (canonicalTopCycle X n hX)
  obtain ⟨y, hy⟩ := closedImmersion_relative_cap_support X s (2 * p) (2 * r) β w
  refine ⟨y, ?_⟩
  rw [rationalCycleHomologyClass_single X n p r hX hpr z hz]
  change homologyMap ℚ (2 * r) (TopCat.ofHom (Point.continuousMap s)) y =
    singularCohomologyCap ℚ (TopCat.of (ComplexPoint X)) (2 * p) (2 * r)
      (cupComparison X (2 * p) (cycleComponentSheafClass X z hz)) w
  rw [he]
  exact hy

#print axioms primeCappedClass_supported
end HodgeLean.Foundations.Motives
