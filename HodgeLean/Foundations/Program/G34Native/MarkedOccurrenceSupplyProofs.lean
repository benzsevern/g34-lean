module

public import HodgeLean.Foundations.AbelianQuotient.Basic
public import HodgeLean.Adapters.AbelianHomPullbackDefs

@[expose] public section

noncomputable section

open CategoryTheory AlgebraicGeometry AlgebraicGeometry.ComplexPoint
open HodgeLean.Adapters HodgeLean.Foundations
open scoped CategoryTheory.MonObj

namespace HodgeLean.Foundations.Program.G34Native

theorem ordered_complement_quotients_of_subvarieties_aux
    {I : Type*} {r : ℕ}
    (J : I → AbelianQuotient.Variety)
    (N : ∀ s, Fin r → AbelianQuotient.Subvariety (J s)) :
    ∃ q : ∀ s j, AbelianQuotient.Projection (N s j),
      (∀ s j, Function.Surjective (Point.map (q s j).map.hom)) ∧
      (∀ s j, {x : ComplexPoint (J s).X | Point.map (q s j).map.hom x = 1} =
        Set.range (Point.map (N s j).inclusion.hom)) ∧
      (∀ s j, LinearMap.range (homPullback (q s j).map.hom 1) =
        LinearMap.ker (homPullback (N s j).inclusion.hom 1)) := by
  classical
  have hexists (s : I) (j : Fin r) :
      ∃ q : AbelianQuotient.Projection (N s j),
        Function.Surjective (Point.map q.map.hom) ∧
        {x : ComplexPoint (J s).X | Point.map q.map.hom x = 1} =
          Set.range (Point.map (N s j).inclusion.hom) := by
    obtain ⟨q, hsurj, hker, _⟩ := AbelianQuotient.quotient_exists (N s j)
    exact ⟨q, hsurj, hker⟩
  choose q hsurj hker using hexists
  exact ⟨q, hsurj, hker, fun s j => (AbelianQuotient.quotient_h1 (q s j)
    (hsurj s j) (hker s j)).2⟩

end HodgeLean.Foundations.Program.G34Native
