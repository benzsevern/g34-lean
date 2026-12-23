module

public import HodgeLean.Foundations.Library.BaseChange.KoszulContractionStepsDefs
public import Mathlib.CategoryTheory.Preadditive.AdditiveFunctor

/-! # The locally contractible projective Koszul complex from the Koszul contraction

`projectiveKoszulComplexLocallyContractible_of_steps`: apply `KoszulComplexContractible` in the
category of modules on `ℙⁿ_k` to the twists `𝒪(e)` and the commuting maps of
`TwistingCoordinateMaps`; near a point, the pullback to the open on which some `xₗ` is invertible
is an additive functor (it preserves finite colimits), so the complex is contractible there.
-/

@[expose] public section

noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

open HodgeLean.Foundations.Library.BaseChange.KoszulComplexSteps
  (ProjectiveKoszulComplexLocallyContractible)
open HodgeLean.Foundations.Library.BaseChange.KoszulContractionSteps
  (KoszulComplexContractible TwistingCoordinateMaps)

attribute [local instance] MvPolynomial.gradedAlgebra
attribute [local instance] Abelian.hasFiniteBiproducts

namespace HodgeLean.Foundations.Library.BaseChange.KoszulContractionAssembly

universe u

/-- On any scheme, the Koszul complex of commuting maps `xₗ e : O e ⟶ O (e + 1)` such that near
every point some `xₗ` pulls back to isomorphisms is a complex that is contractible after pullback
to an open neighbourhood of every point: pullback to an open preserves finite colimits, so it is
additive.
Source: Stacks Project (2026), §15.28, citation not checked against the text. -/
theorem locallyContractible_of_coordinateMaps (hK : KoszulComplexContractible.{u})
    {X : Scheme.{u}} (n d : ℕ) (O : ℕ → X.Modules) (x : Fin (n + 1) → ∀ e : ℕ, O e ⟶ O (e + 1))
    (hcomm : ∀ l m e, x l e ≫ x m (e + 1) = x m e ≫ x l (e + 1))
    (hloc : ∀ y : X, ∃ l : Fin (n + 1), ∃ U : X.Opens, y ∈ U ∧
      ∀ e, IsIso ((Scheme.Modules.pullback U.ι).map (x l e))) :
    ∃ δ : ∀ j : ℕ, (⨁ fun _ : Fin (Nat.choose (n + 1) j) => O (d + j)) ⟶
        (⨁ fun _ : Fin (Nat.choose (n + 1) (j + 1)) => O (d + (j + 1))),
      (∀ j, δ j ≫ δ (j + 1) = 0) ∧
      ∀ y : X, ∃ U : X.Opens, y ∈ U ∧
        ∃ h : ∀ j : ℕ, (Scheme.Modules.pullback U.ι).obj
              (⨁ fun _ : Fin (Nat.choose (n + 1) (j + 1)) => O (d + (j + 1))) ⟶
            (Scheme.Modules.pullback U.ι).obj (⨁ fun _ : Fin (Nat.choose (n + 1) j) => O (d + j)),
          (Scheme.Modules.pullback U.ι).map (δ 0) ≫ h 0 = 𝟙 _ ∧
          (∀ j < n, h j ≫ (Scheme.Modules.pullback U.ι).map (δ j) +
              (Scheme.Modules.pullback U.ι).map (δ (j + 1)) ≫ h (j + 1) = 𝟙 _) ∧
          h n ≫ (Scheme.Modules.pullback U.ι).map (δ n) = 𝟙 _ := by
  have hobt := @hK _ _ _ _ n d O x hcomm
  obtain ⟨δ, hδ, hF⟩ := hobt
  refine ⟨δ, hδ, fun y => ?_⟩
  obtain ⟨l, U, hyU, hiso⟩ := hloc y
  have hcolim : PreservesFiniteColimits (Scheme.Modules.pullback U.ι) := inferInstance
  have : (Scheme.Modules.pullback U.ι).Additive :=
    preservesFiniteColimits_le_additiveFunctor _ _ (Scheme.Modules.pullback U.ι) hcolim
  have hobt₂ := hF (Scheme.Modules.pullback U.ι) l hiso
  obtain ⟨h, h0, hmid, hn⟩ := hobt₂
  exact ⟨U, hyU, h, h0, hmid, hn⟩

/-- The locally contractible twisted Koszul complex on standard projective space from the Koszul
contraction of commuting maps and the coordinate maps between the twists. Source: Stacks Project
(2026), §15.28 and Lemma 36.16.2 (Tag 0BQS), citation not checked against the text. -/
theorem projectiveKoszulComplexLocallyContractible_of_steps
    (hK : KoszulComplexContractible.{u}) (hx : TwistingCoordinateMaps.{u}) :
    ProjectiveKoszulComplexLocallyContractible.{u} := by
  intro k _ n d
  have hobt := @hx k _ n
  obtain ⟨x, hcomm, hloc⟩ := hobt
  exact locallyContractible_of_coordinateMaps hK n d
    (ProjSpace.twistingSheaf k n).tensorPow x hcomm hloc

#print axioms locallyContractible_of_coordinateMaps
#print axioms projectiveKoszulComplexLocallyContractible_of_steps

end HodgeLean.Foundations.Library.BaseChange.KoszulContractionAssembly
