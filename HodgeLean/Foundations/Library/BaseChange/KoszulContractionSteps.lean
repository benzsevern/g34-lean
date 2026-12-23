module

public import HodgeLean.Foundations.Library.BaseChange.KoszulContractionStepsProofs

/-! # One-step statements under the locally contractible projective Koszul complex

The Koszul complex of commuting maps `xₗ : O e ⟶ O (e + 1)` in a preadditive category with finite
biproducts is a complex that becomes contractible under every additive functor making one `xₗ`
invertible; on standard projective space over a field the coordinate sections give commuting maps
`𝒪(e) ⟶ 𝒪(e + 1)`, one of which is invertible near every point. Together they give
`KoszulComplexSteps.ProjectiveKoszulComplexLocallyContractible`
(`KoszulContractionAssembly.projectiveKoszulComplexLocallyContractible_of_steps`). Koszul complexes
of non-commuting maps and Koszul complexes that are exact without a locally invertible term are
outside these statements.
-/

@[expose] public section

noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

attribute [local instance] MvPolynomial.gradedAlgebra

namespace HodgeLean.Foundations.Library.BaseChange.KoszulContractionSteps

universe u

/-- The Koszul complex of commuting maps in a preadditive category with finite biproducts is a
complex that becomes contractible under every additive functor making one of the maps invertible.
Source: Stacks Project (2026), §15.28, citation not checked against the text. -/
theorem koszulComplexContractible : KoszulComplexContractible.{u} :=
  koszulComplexContractible_aux

example {C : Type (u + 1)} [Category.{u} C] [Preadditive C] [HasFiniteBiproducts C] (A : C)
    (d : ℕ) :
    ∃ δ : ∀ j : ℕ, (⨁ fun _ : Fin (Nat.choose (0 + 1) j) => (fun _ : ℕ => A) (d + j)) ⟶
      (⨁ fun _ : Fin (Nat.choose (0 + 1) (j + 1)) => (fun _ : ℕ => A) (d + (j + 1))),
      ∀ j, δ j ≫ δ (j + 1) = 0 := by
  have hobt := @koszulComplexContractible C _ _ _ 0 d (fun _ => A) (fun _ _ => 𝟙 A)
    (fun _ _ _ => rfl)
  obtain ⟨δ, hδ, -⟩ := hobt
  exact ⟨δ, hδ⟩

/-- On standard projective space over a field the coordinate sections give commuting maps
`𝒪(e) ⟶ 𝒪(e + 1)`, one of which is invertible near every point. Source: Hartshorne, Algebraic
Geometry (1977), Chapter II, Proposition 5.12, citation not checked against the text. -/
theorem twistingCoordinateMaps : TwistingCoordinateMaps.{u} :=
  twistingCoordinateMaps_aux

example {k : Type u} [Field k] (n : ℕ) :
    ∃ x : Fin (n + 1) → ∀ e : ℕ, (ProjSpace.twistingSheaf k n).tensorPow e ⟶
        (ProjSpace.twistingSheaf k n).tensorPow (e + 1),
      ∀ l m e, x l e ≫ x m (e + 1) = x m e ≫ x l (e + 1) := by
  have hobt := @twistingCoordinateMaps k _ n
  obtain ⟨x, hx, -⟩ := hobt
  exact ⟨x, hx⟩

end HodgeLean.Foundations.Library.BaseChange.KoszulContractionSteps
