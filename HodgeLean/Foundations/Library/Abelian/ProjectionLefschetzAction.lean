module
-- shake: keep-all

public import HodgeLean.Foundations.Library.Abelian.ProjectionLefschetzActionProofs

/-!
An implication from a positive multiplication retraction gives a degree-one
action intertwining projection pullback with the ambient Lefschetz action.
The geometric retraction and invariant exterior lift are separate inputs.
-/

@[expose] public section

noncomputable section

open CategoryTheory AlgebraicGeometry
open HodgeLean.Adapters HodgeLean.RealDefs
open scoped CategoryTheory.MonObj TensorProduct

namespace HodgeLean.Foundations

/-- A positive multiplication retraction transfers the Lefschetz action
through the complex degree-one projection pullback.
Source: Milne, *Lefschetz classes on abelian varieties*, Duke Math. J. 96 (1999),
§1 (centralizer of endomorphisms); G34 v1.5, Proposition 4.6, step 2. -/
theorem projectionPullback_lefschetz_intertwines
    {J A : AbelianQuotient.Variety} (pol : HQ J.X 2)
    (inc : AbelianQuotient.Hom A J) (proj : AbelianQuotient.Hom J A)
    (degree : ℕ) (hpos : 0 < degree)
    (hret : inc.hom ≫ proj.hom = 𝟙 A.X ^ degree) :
    ∃ act : Module.End ℂ (ℂ ⊗[ℚ] HQ J.X 1) → Module.End ℂ (ℂ ⊗[ℚ] HQ A.X 1),
      ∀ u ∈ Program.g32p_lefschetz J.X pol,
        u ∘ₗ (homPullback proj.hom 1).baseChange ℂ =
          (homPullback proj.hom 1).baseChange ℂ ∘ₗ act u :=
  projectionPullback_lefschetz_intertwines_aux pol inc proj degree hpos hret

example
    {J A : AbelianQuotient.Variety} (pol : HQ J.X 2)
    (inc : AbelianQuotient.Hom A J) (proj : AbelianQuotient.Hom J A)
    (degree : ℕ) (hpos : 0 < degree)
    (hret : inc.hom ≫ proj.hom = 𝟙 A.X ^ degree) :
    ∃ act : Module.End ℂ (ℂ ⊗[ℚ] HQ J.X 1) → Module.End ℂ (ℂ ⊗[ℚ] HQ A.X 1),
      ∀ u ∈ Program.g32p_lefschetz J.X pol,
        u ∘ₗ (homPullback proj.hom 1).baseChange ℂ =
          (homPullback proj.hom 1).baseChange ℂ ∘ₗ act u :=
  projectionPullback_lefschetz_intertwines pol inc proj degree hpos hret

end HodgeLean.Foundations
