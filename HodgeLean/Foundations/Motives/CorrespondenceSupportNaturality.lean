module

public import HodgeLean.Foundations.Motives.CorrespondenceFamilyHomotopy

@[expose] public section

/-! # Naturality of forgetting relative supports
-/

noncomputable section
open CategoryTheory AlgebraicTopology AlgebraicTopology.Singular
namespace HodgeLean.Foundations.Motives
set_option maxHeartbeats 400000
set_option backward.isDefEq.respectTransparency false

/-- The absolute-to-relative homology projection commutes with maps of pairs. -/
theorem relativeHomologyProjection_map
    (R : Type) [CommRing R] {X Y : TopPair} (f : X ⟶ Y) (n : ℕ)
    (z : Homology R X.fst n) :
    relativeHomologyMap R n f ((relativeHomologyProjection R X n).hom z) =
      (relativeHomologyProjection R Y n).hom (homologyMap R n (TopPair.Hom.fst f) z) := by
  change ((HomologicalComplex.homologyMap (relativeChainProjection R X) n) ≫
    HomologicalComplex.homologyMap ((relativeChainFunctor R).map f) n).hom z =
    ((HomologicalComplex.homologyMap
      (((singularChainComplexFunctor (ModuleCat R)).obj (ModuleCat.of R R)).map
        (TopPair.Hom.fst f)) n) ≫
      HomologicalComplex.homologyMap (relativeChainProjection R Y) n).hom z
  rw [← HomologicalComplex.homologyMap_comp, ← HomologicalComplex.homologyMap_comp,
    TopPair.Homotopy.relativeChainProjection_naturality]

/-- Forgetting that a cohomology class is relative commutes with pullback of pairs. -/
theorem relativeCohomologyToAbsolute_map
    (R : Type) [Field R] {X Y : TopPair} (f : X ⟶ Y) (n : ℕ)
    (β : RelativeCohomology R Y n) :
    relativeCohomologyToAbsolute R X n (relativeCohomologyMap R n f β) =
      cohomologyMap R n (TopPair.Hom.fst f) (relativeCohomologyToAbsolute R Y n β) := by
  apply (cohomologyEquivDualHomology R X.fst n).injective
  apply LinearMap.ext
  intro z
  simp only [cohomologyEquivDualHomology_relativeCohomologyToAbsolute,
    relativeCohomologyEquivDualHomology_relativeCohomologyMap,
    cohomologyEquivDualHomology_cohomologyMap]
  rw [relativeHomologyProjection_map]

end HodgeLean.Foundations.Motives
