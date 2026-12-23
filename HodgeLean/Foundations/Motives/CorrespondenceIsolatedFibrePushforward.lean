module

public import HodgeLean.Foundations.Motives.CorrespondenceIsolatedNeighbourhoodContribution
public import HodgeLean.Foundations.Motives.CorrespondenceFibreLocalizationMap
public import HodgeLean.Foundations.Library.AlgebraicGeometry.SingularCycles.RamifiedDefs

@[expose] public section

/-! # Isolated-neighbourhood computation of actual fibre contributions
-/
noncomputable section
open CategoryTheory AlgebraicTopology.Singular HodgeLean.RealDefs
open AlgebraicGeometry.SingularCycles
namespace HodgeLean.Foundations.Motives
set_option maxHeartbeats 400000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

/-- Each actual fibre contribution pushes forward through the original
isolated-neighbourhood pair map, with inverse open excision retained.
Source: Hatcher, Algebraic Topology, §2.2, Proposition 2.30. -/
theorem fibre_contribution_pushforward_isolated {X Y : TopCat.{0}} [T1Space X]
    (f : X ⟶ Y) (x : X) (hfinite : (f ⁻¹' ({f x} : Set Y)).Finite)
    (U : Set X) (hU : IsOpen U) (hxU : x ∈ U)
    (hiso : ∀ u ∈ U, f u = f x → u = x) (n : ℕ)
    (α : RelativeHomology ℚ (pointComplementPair x) n) :
    relativeHomologyMap ℚ n (fibreComplementPairMap f (f x))
      (finiteSupportContribution X (f ⁻¹' ({f x} : Set Y)) hfinite n ⟨x, rfl⟩ α) =
        relativeHomologyMap ℚ n (isolatedPairMap f U x hiso)
          ((neighborhoodPointComplementRelativeHomologyIso U x hU hxU n).inv α) := by
  have hc := isolated_neighbourhood_excision_contribution X
    (f ⁻¹' ({f x} : Set Y)) hfinite U ⟨x, rfl⟩ hiso hU hxU n α
  rw [← hc, ← LinearMap.comp_apply, ← relativeHomologyMap_comp]
  have he : isolatedSupportNeighbourhoodPairMap X (f ⁻¹' ({f x} : Set Y)) U
      ⟨x, rfl⟩ hiso ≫ fibreComplementPairMap f (f x) = isolatedPairMap f U x hiso := by
    apply MorphismProperty.Arrow.Hom.ext <;> rfl
  rw [he]

#print axioms fibre_contribution_pushforward_isolated
end HodgeLean.Foundations.Motives
