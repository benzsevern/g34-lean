module

public import HodgeLean.Foundations.Library.BaseChange.ClosedImmersionKoszulProofs

/-! # One-step statements under the closed-immersion Euler recurrence

Euler additivity in short exact sequences of quasi-coherent modules on one ordered affine cover of
a separated scheme over a field, the Euler value of a finite biproduct power, and the splitting of
the twisted coordinate Koszul complex on a closed subscheme of standard projective space into short
exact sequences. Together they give the closed-immersion Euler recurrence
(`ClosedImmersionKoszulAssembly.closedImmersionEulerDifference_of_koszul`). Individual cohomology
groups, non-quasi-coherent modules and non-separated schemes are outside these statements.
-/

@[expose] public section

noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory
open Scheme.Modules BigOperators

attribute [local instance] MvPolynomial.gradedAlgebra
attribute [local instance] Abelian.hasFiniteBiproducts

namespace HodgeLean.Foundations.Library.BaseChange.ClosedImmersionKoszul

open HodgeLean.Foundations.Library.BaseChange.FibreEulerConstancy (HasOrderedCechEulerValue)

universe u

/-- Euler values are additive in short exact sequences of quasi-coherent modules on one ordered
affine cover of a separated scheme over a field. Source: Stacks Project (2026), Lemma 30.2.6 (Tag
01XD) and §33.33, Lemma 33.33.2, citation not checked against the text. -/
theorem orderedCechEulerShortExact : OrderedCechEulerShortExact.{u} :=
  orderedCechEulerShortExact_aux

example {k : Type u} [Field k] {X : Scheme.{u}} (f : X ⟶ Spec (.of k)) [IsSeparated f]
    (S : ShortComplex X.Modules) (hS : S.ShortExact) (h₁ : S.X₁.IsQuasicoherent)
    (h₂ : S.X₂.IsQuasicoherent) (h₃ : S.X₃.IsQuasicoherent) (K : X.OrderedAffineCover) (χ : ℤ)
    (hA : HasOrderedCechEulerValue f S.X₁ K χ) (hB : HasOrderedCechEulerValue f S.X₂ K χ) :
    HasOrderedCechEulerValue f S.X₃ K 0 := by
  simpa using orderedCechEulerShortExact f S hS h₁ h₂ h₃ K χ χ hA hB

/-- The Euler value of the biproduct of `m` copies of a module is `m` times its Euler value. Source:
Hartshorne, Algebraic Geometry (1977), Chapter III, §4, citation not checked against the text. -/
theorem orderedCechEulerBiproductPower : OrderedCechEulerBiproductPower.{u} :=
  orderedCechEulerBiproductPower_aux

example {k : Type u} [Field k] {X : Scheme.{u}} (f : X ⟶ Spec (.of k)) (N : X.Modules)
    (K : X.OrderedAffineCover) (χ : ℤ) (h : HasOrderedCechEulerValue f N K χ) :
    HasOrderedCechEulerValue f (⨁ fun _ : Fin 2 => N) K (2 * χ) := by
  simpa using orderedCechEulerBiproductPower f N K 2 χ h

/-- The twisted coordinate Koszul complex on a closed subscheme of standard projective space over a
field splits into short exact sequences of quasi-coherent modules. Source: Stacks Project (2026),
Lemma 36.16.2 (Tag 0BQS) and Lemma 33.33.2, citation not checked against the text. -/
theorem closedImmersionKoszulSplitting : ClosedImmersionKoszulSplitting.{u} :=
  closedImmersionKoszulSplitting_aux

example {k : Type u} [Field k] {X : Scheme.{u}}
    (j : X ⟶ Proj (MvPolynomial.homogeneousSubmodule (Fin (0 + 1)) k))
    [IsClosedImmersion j] (M : X.Modules) [M.IsQuasicoherent] [M.IsFiniteType] (d : ℕ) :
    ∃ Z : ℕ → X.Modules,
      Nonempty (Z 0 ≅ M ⊗ (Scheme.Modules.pullback j).obj
        ((ProjSpace.twistingSheaf k 0).tensorPow d)) := by
  obtain ⟨Z, h₀, -, -⟩ := closedImmersionKoszulSplitting 0 j M d
  exact ⟨Z, h₀⟩

end HodgeLean.Foundations.Library.BaseChange.ClosedImmersionKoszul
