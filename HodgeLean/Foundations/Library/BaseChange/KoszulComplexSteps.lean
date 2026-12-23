module

public import HodgeLean.Foundations.Library.BaseChange.KoszulComplexStepsProofs

/-! # One-step statements under the projective Koszul splitting

The twisted coordinate Koszul complex on standard projective space over a field exists as a
complex of modules that is contractible after pullback to an open neighbourhood of every point;
a complex of quasi-coherent modules on a scheme that is contractible near every point breaks,
through its images, into short exact sequences of quasi-coherent modules that split near every
point. Together they give `KoszulSplittingSteps.ProjectiveKoszulLocallySplit`
(`KoszulComplexAssembly.projectiveKoszulLocallySplit_of_complex`). Koszul complexes of other
sequences, complexes that are exact but not locally contractible, and resolutions in a derived
category are outside these statements.
-/

@[expose] public section

noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory
open Scheme.Modules BigOperators

attribute [local instance] MvPolynomial.gradedAlgebra
attribute [local instance] Abelian.hasFiniteBiproducts

namespace HodgeLean.Foundations.Library.BaseChange.KoszulComplexSteps

universe u

/-- The twisted coordinate Koszul complex on standard projective space over a field is a complex of
modules that is contractible after pullback to an open neighbourhood of every point. Source: Stacks
Project (2026), §15.28 and Lemma 36.16.2 (Tag 0BQS), citation not checked against the text. -/
theorem projectiveKoszulComplexLocallyContractible :
    ProjectiveKoszulComplexLocallyContractible.{u} :=
  projectiveKoszulComplexLocallyContractible_aux

example {k : Type u} [Field k] (d : ℕ) :
    ∃ δ : ∀ j : ℕ, (⨁ fun _ : Fin (Nat.choose (0 + 1) j) =>
        (ProjSpace.twistingSheaf k 0).tensorPow (d + j)) ⟶
      (⨁ fun _ : Fin (Nat.choose (0 + 1) (j + 1)) =>
        (ProjSpace.twistingSheaf k 0).tensorPow (d + (j + 1))),
      ∀ j, δ j ≫ δ (j + 1) = 0 := by
  have hobt := @projectiveKoszulComplexLocallyContractible k _ 0 d
  obtain ⟨δ, hδ, -⟩ := hobt
  exact ⟨δ, hδ⟩

/-- A complex of quasi-coherent modules on a scheme that is contractible near every point breaks,
through its images, into short exact sequences of quasi-coherent modules that split near every
point.
Source: Weibel, An Introduction to Homological Algebra (1994), §1.4, and Stacks Project (2026),
§17.3, citation not checked against the text. -/
theorem locallyContractibleComplexSplits : LocallyContractibleComplexSplits.{u} :=
  locallyContractibleComplexSplits_aux

example {X : Scheme.{u}} (K : ℕ → X.Modules) (δ : ∀ j : ℕ, K j ⟶ K (j + 1))
    (hδ : ∀ j, δ j ≫ δ (j + 1) = 0)
    (hK : ∀ j, SheafOfModules.IsQuasicoherent (R := X.ringCatSheaf) (K j))
    (hloc : ∀ x : X, ∃ U : X.Opens, x ∈ U ∧
      ∃ h : ∀ j : ℕ, (Scheme.Modules.pullback U.ι).obj (K (j + 1)) ⟶
          (Scheme.Modules.pullback U.ι).obj (K j),
        (Scheme.Modules.pullback U.ι).map (δ 0) ≫ h 0 = 𝟙 _ ∧
        (∀ j < 0, h j ≫ (Scheme.Modules.pullback U.ι).map (δ j) +
            (Scheme.Modules.pullback U.ι).map (δ (j + 1)) ≫ h (j + 1) = 𝟙 _) ∧
        h 0 ≫ (Scheme.Modules.pullback U.ι).map (δ 0) = 𝟙 _) :
    Nonempty (K 0 ≅ K 1) := by
  have hobt := locallyContractibleComplexSplits 0 K δ hδ hK hloc
  obtain ⟨W, ⟨w₀⟩, ⟨w₁⟩, -⟩ := hobt
  exact ⟨w₀.symm ≪≫ w₁⟩

end HodgeLean.Foundations.Library.BaseChange.KoszulComplexSteps
