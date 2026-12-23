module

public import HodgeLean.Foundations.Library.BaseChange.KoszulSplittingStepsProofs

/-! # One-step statements under the Koszul splitting on a closed subscheme

The twisted coordinate Koszul complex on standard projective space over a field splits into
locally split short exact sequences of quasi-coherent modules; a locally split short exact
sequence stays short exact after pullback along any morphism and tensor product with any module;
the tensor product of two quasi-coherent modules is quasi-coherent. Together they give the Koszul
splitting on a closed subscheme (`KoszulSplittingAssembly.closedImmersionKoszulSplitting_of_steps`).
Koszul complexes of other sequences, non-split sequences and flatness are outside these
statements.
-/

@[expose] public section

noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory
open Scheme.Modules BigOperators

attribute [local instance] MvPolynomial.gradedAlgebra
attribute [local instance] Abelian.hasFiniteBiproducts

namespace HodgeLean.Foundations.Library.BaseChange.KoszulSplittingSteps

universe u

/-- The twisted coordinate Koszul complex on standard projective space over a field splits into
locally split short exact sequences of quasi-coherent modules. Source: Stacks Project (2026), §15.28
and Lemma 36.16.2 (Tag 0BQS), citation not checked against the text. -/
theorem projectiveKoszulLocallySplit : ProjectiveKoszulLocallySplit.{u} :=
  projectiveKoszulLocallySplit_aux

example {k : Type u} [Field k] (d : ℕ) :
    ∃ W : ℕ → (Proj (MvPolynomial.homogeneousSubmodule (Fin (0 + 1)) k)).Modules,
      Nonempty (W 0 ≅ (ProjSpace.twistingSheaf k 0).tensorPow d) := by
  have hobt := @projectiveKoszulLocallySplit k _ 0 d
  obtain ⟨W, h₀, -, -⟩ := hobt
  exact ⟨W, h₀⟩

/-- A locally split short exact sequence stays short exact after pullback along any morphism of
schemes and tensor product with any module.
Source: Stacks Project (2026), §17.3, §17.13 and §17.16, citation not checked against the text. -/
theorem locallySplitPullbackTensor : LocallySplitPullbackTensor.{u} :=
  locallySplitPullbackTensor_aux

example {X Y : Scheme.{u}} (j : X ⟶ Y) (M : X.Modules) (T : ShortComplex Y.Modules)
    (hT : T.ShortExact) (s : T.Splitting) :
    ∃ S : ShortComplex X.Modules, S.ShortExact ∧
      Nonempty (S.X₂ ≅ M ⊗ (Scheme.Modules.pullback j).obj T.X₂) := by
  have hobt := locallySplitPullbackTensor j M T hT
    (fun y => ⟨⊤, (show y ∈ (⊤ : Y.Opens) from trivial), ⟨s.map _⟩⟩)
  obtain ⟨S, hS, -, h₂, -⟩ := hobt
  exact ⟨S, hS, h₂⟩

/-- The tensor product of two quasi-coherent modules on a scheme is quasi-coherent. Source:
Hartshorne, Algebraic Geometry (1977), Chapter II, Proposition 5.2(e), citation not checked against
the text. -/
theorem modulesTensorQuasicoherent : ModulesTensorQuasicoherent.{u} :=
  modulesTensorQuasicoherent_aux

example {X : Scheme.{u}} (M : X.Modules) (hM : M.IsQuasicoherent) :
    (M ⊗ M).IsQuasicoherent :=
  modulesTensorQuasicoherent M M hM hM

end HodgeLean.Foundations.Library.BaseChange.KoszulSplittingSteps
