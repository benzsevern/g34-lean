module

public import HodgeLean.Foundations.Library.QuotientDuality.ProperCycleSupportCollar
public import HodgeLean.Foundations.Library.QuotientDuality.ProperCycleOpenCollarSubspace
public import HodgeLean.Foundations.Library.QuotientDuality.ProperCycleReducedMaps

@[expose] public section

/-! # Retained actual collars of original projective algebraic supports -/

noncomputable section
set_option maxHeartbeats 400000
open CategoryTheory AlgebraicGeometry AlgebraicGeometry.ComplexPoint TopologicalSpace
namespace HodgeLean.Foundations.QuotientDuality

/-- Every original algebraic closed support in a projective complex scheme has actual retained neighborhood maps and a
deformation. Source: properCycle_projective_closed_neighborhood_deformation; properCycle_open_collar_as_subspace. -/
lemma properCycle_projective_support_collar_nonempty
    (X : Over (Spec ↧ℂ)) [IsProjective X.hom] (S : Closeds X.left) :
    Nonempty (ProperCycleSupportCollar (TopCat.of (ComplexPoint X))
      (Point.underlying ⁻¹' (S : Set X.left))) := by
  let Z : Over (Spec ↧ℂ) := Over.mk (reducedClosedStructureMap X.hom S)
  let i : Z ⟶ X := properCycle_reduced_closed_map X S
  have hrange : Set.range (Point.map i) = Point.underlying ⁻¹' (S : Set X.left) := by
    rw [range_map_of_closedImmersion]
    change {z : ComplexPoint X | z.underlying ∈ Set.range (reducedClosedSubschemeι _)} = _
    rw [range_reducedClosedSubschemeι]
    rfl
  have hc := properCycle_projective_closed_neighborhood_deformation X Z i
  dsimp only at hc
  rw [hrange] at hc
  obtain ⟨U, j, k, hj, hk, r, hjr, H, _⟩ := hc
  obtain ⟨V, hV, hSV, jV, rV, hfactor, hfix, ⟨HV⟩⟩ :=
    properCycle_open_collar_as_subspace (TopCat.of (ComplexPoint X)) _ U j k hj hk r hjr H
  exact ⟨⟨V, hV, hSV, jV, rV, hfactor, hfix, HV⟩⟩

/-- Choose actual collar data, retaining every original topological map used by supported cap.
Source: properCycle_projective_support_collar_nonempty. -/
def properCycle_projective_support_collar
    (X : Over (Spec ↧ℂ)) [IsProjective X.hom] (S : Closeds X.left) :
    ProperCycleSupportCollar (TopCat.of (ComplexPoint X))
      (Point.underlying ⁻¹' (S : Set X.left)) :=
  Classical.choice (properCycle_projective_support_collar_nonempty X S)

end HodgeLean.Foundations.QuotientDuality
