module

public import HodgeLean.Foundations.Motives.CorrespondenceAffineFamilyParameter

@[expose] public section

/-! # Projective presentations after closed immersions
-/

noncomputable section
open CategoryTheory AlgebraicGeometry
namespace HodgeLean.Foundations.Motives

/-- A closed immersion into a projective scheme retains the explicit
finite-dimensional projective presentation over the same base. -/
theorem projective_precompose_closedImmersion
    {S T B : Scheme.{0}} (i : S ⟶ T) [IsClosedImmersion i]
    (q : T ⟶ B) [IsProjective q] : IsProjective (i ≫ q) := by
  obtain ⟨P⟩ := IsProjective.nonempty_presentation (f := q)
  letI := P.isClosedImmersion
  exact ⟨⟨{ ambientDimension := P.ambientDimension
            immersion := i ≫ P.immersion
            immersion_toBase := by rw [Category.assoc, P.immersion_toBase] }⟩⟩

end HodgeLean.Foundations.Motives
