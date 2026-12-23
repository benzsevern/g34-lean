module

public import HodgeLean.Foundations.Library.BaseChange.FibreEulerConstancyDefs
public import Mathlib.Algebra.Category.ModuleCat.Sheaf.Abelian
public import Mathlib.Algebra.Category.Grp.FilteredColimits

/-! # One-step propositions under the closed-immersion Euler recurrence

Three steps whose conjunction gives `ClosedImmersionEulerDifference`
(`ClosedImmersionKoszulAssembly.closedImmersionEulerDifference_of_koszul`): Euler additivity in
short exact sequences on one cover, the Euler value of a finite power of a module, and the splitting
of the twisted coordinate Koszul complex on a closed subscheme of standard projective space into
short exact sequences.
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

/-- On one ordered affine cover of a separated scheme over a field, Euler values are additive in a
short exact sequence of quasi-coherent modules: from the submodule and the middle term to the
quotient.
Source: Stacks Project (2026), Lemma 30.2.6 (Tag 01XD, affine Čech complexes of quasi-coherent
modules are exact in short exact sequences) and §33.33, Lemma 33.33.2 (additivity of the Euler
characteristic), citation not checked against the text. -/
def OrderedCechEulerShortExact : Prop :=
  ∀ {k : Type u} [Field k] {X : Scheme.{u}} (f : X ⟶ Spec (.of k)) [IsSeparated f]
    (S : ShortComplex X.Modules), S.ShortExact →
    S.X₁.IsQuasicoherent → S.X₂.IsQuasicoherent → S.X₃.IsQuasicoherent →
    ∀ (K : X.OrderedAffineCover) (χ₁ χ₂ : ℤ),
      HasOrderedCechEulerValue f S.X₁ K χ₁ → HasOrderedCechEulerValue f S.X₂ K χ₂ →
      HasOrderedCechEulerValue f S.X₃ K (χ₂ - χ₁)

/-- The Euler value of the biproduct of `m` copies of a module is `m` times its Euler value.
Source: Hartshorne, Algebraic Geometry (1977), Chapter III, §4 (the Čech complex of a finite direct
sum is the direct sum of the Čech complexes), citation not checked against the text. -/
def OrderedCechEulerBiproductPower : Prop :=
  ∀ {k : Type u} [Field k] {X : Scheme.{u}} (f : X ⟶ Spec (.of k)) (N : X.Modules)
    (K : X.OrderedAffineCover) (m : ℕ) (χ : ℤ),
    HasOrderedCechEulerValue f N K χ →
    HasOrderedCechEulerValue f (⨁ fun _ : Fin m => N) K ((m : ℤ) * χ)

/-- On a closed subscheme of standard projective space over a field, the coordinate Koszul complex
twisted by `d + n + 1`, pulled back and tensored with a quasi-coherent module `M`, splits into short
exact sequences `0 → Z i → ⨁_{C(n+1, i+1)} F (d + i + 1) → Z (i + 1) → 0` of quasi-coherent modules,
with `Z 0 ≅ F d` and `Z n ≅ F (d + n + 1)`, where `F e` is `M` tensored with the pulled-back twist
`𝒪(e)`. Source: Stacks Project (2026), Lemma 36.16.2 (Tag 0BQS, the Koszul complex of the
coordinates on projective space is exact) and Lemma 33.33.2, citation not checked against the text;
the complex is split exact on each standard chart, so pullback and tensor product keep it exact. -/
def ClosedImmersionKoszulSplitting : Prop :=
  ∀ {k : Type u} [Field k] (n : ℕ) {X : Scheme.{u}}
    (j : X ⟶ Proj (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) k))
    [IsClosedImmersion j] (M : X.Modules) [M.IsQuasicoherent] [M.IsFiniteType] (d : ℕ),
    let F := fun e : ℕ => M ⊗ (Scheme.Modules.pullback j).obj ((ProjSpace.twistingSheaf k n).tensorPow e)
    ∃ Z : ℕ → X.Modules, Nonempty (Z 0 ≅ F d) ∧ Nonempty (Z n ≅ F (d + (n + 1))) ∧
      ∀ i < n, ∃ S : ShortComplex X.Modules, S.ShortExact ∧
        S.X₁.IsQuasicoherent ∧ S.X₂.IsQuasicoherent ∧ S.X₃.IsQuasicoherent ∧
        Nonempty (S.X₁ ≅ Z i) ∧
        Nonempty (S.X₂ ≅ ⨁ fun _ : Fin (Nat.choose (n + 1) (i + 1)) => F (d + (i + 1))) ∧
        Nonempty (S.X₃ ≅ Z (i + 1))

end HodgeLean.Foundations.Library.BaseChange.ClosedImmersionKoszul
