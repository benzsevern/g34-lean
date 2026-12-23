module

public import HodgeLean.Foundations.Library.BaseChange.ClosedImmersionKoszulDefs

/-! # One-step propositions under the Koszul splitting on a closed subscheme

Three steps whose conjunction gives `ClosedImmersionKoszulSplitting`
(`KoszulSplittingAssembly.closedImmersionKoszulSplitting_of_steps`): the twisted coordinate Koszul
complex on standard projective space splits into locally split short exact sequences of
quasi-coherent modules; a locally split short exact sequence stays short exact after pullback and
tensor product with any module; and the tensor product of two quasi-coherent modules is
quasi-coherent.
-/

@[expose] public section

noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory
open Scheme.Modules BigOperators

attribute [local instance] MvPolynomial.gradedAlgebra
attribute [local instance] Abelian.hasFiniteBiproducts

namespace HodgeLean.Foundations.Library.BaseChange.KoszulSplittingSteps

universe u

/-- On standard projective space over a field, the coordinate Koszul complex
`0 → 𝒪(d) → 𝒪(d + 1)^{n + 1} → ⋯ → 𝒪(d + n + 1) → 0` splits into short exact sequences
`0 → W i → ⨁_{C(n+1, i+1)} 𝒪(d + i + 1) → W (i + 1) → 0` of quasi-coherent modules, with
`W 0 ≅ 𝒪(d)` and `W n ≅ 𝒪(d + n + 1)`, each of which splits on an open neighbourhood of every point.
Source: Stacks Project (2026), §15.28 (Koszul complexes; the Koszul complex on a sequence generating
the unit ideal is exact) and Lemma 36.16.2 (Tag 0BQS), citation not checked against the text; on the
standard chart `D₊(xₗ)` the invertible coordinate `xₗ` gives a contracting homotopy. -/
def ProjectiveKoszulLocallySplit : Prop :=
  ∀ {k : Type u} [Field k] (n d : ℕ),
    let O := fun e : ℕ => (ProjSpace.twistingSheaf k n).tensorPow e
    ∃ W : ℕ → (Proj (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) k)).Modules,
      Nonempty (W 0 ≅ O d) ∧ Nonempty (W n ≅ O (d + (n + 1))) ∧
      ∀ i < n,
        ∃ T : ShortComplex (Proj (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) k)).Modules,
        T.ShortExact ∧
        SheafOfModules.IsQuasicoherent
          (R := (Proj (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) k)).ringCatSheaf) T.X₁ ∧
        SheafOfModules.IsQuasicoherent
          (R := (Proj (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) k)).ringCatSheaf) T.X₂ ∧
        SheafOfModules.IsQuasicoherent
          (R := (Proj (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) k)).ringCatSheaf) T.X₃ ∧
        Nonempty (T.X₁ ≅ W i) ∧
        Nonempty (T.X₂ ≅ ⨁ fun _ : Fin (Nat.choose (n + 1) (i + 1)) => O (d + (i + 1))) ∧
        Nonempty (T.X₃ ≅ W (i + 1)) ∧
        ∀ y : Proj (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) k),
          ∃ U : (Proj (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) k)).Opens, y ∈ U ∧
            Nonempty ((T.map (Scheme.Modules.pullback U.ι)).Splitting)

/-- A short exact sequence of modules that splits on an open neighbourhood of every point stays
short exact after pullback along any morphism of schemes and tensor product with any module. Source:
Stacks Project (2026), §17.3 (exactness of a sequence of modules is local) and §17.13, §17.16
(pullback and tensor product of modules commute with restriction to opens), citation not checked
against the text; a split sequence stays split under every additive functor. -/
def LocallySplitPullbackTensor : Prop :=
  ∀ {X Y : Scheme.{u}} (j : X ⟶ Y) (M : X.Modules) (T : ShortComplex Y.Modules), T.ShortExact →
    (∀ y : Y, ∃ U : Y.Opens, y ∈ U ∧ Nonempty ((T.map (Scheme.Modules.pullback U.ι)).Splitting)) →
    ∃ S : ShortComplex X.Modules, S.ShortExact ∧
      Nonempty (S.X₁ ≅ M ⊗ (Scheme.Modules.pullback j).obj T.X₁) ∧
      Nonempty (S.X₂ ≅ M ⊗ (Scheme.Modules.pullback j).obj T.X₂) ∧
      Nonempty (S.X₃ ≅ M ⊗ (Scheme.Modules.pullback j).obj T.X₃)

/-- The tensor product of two quasi-coherent modules on a scheme is quasi-coherent. Source:
Hartshorne, Algebraic Geometry (1977), Chapter II, Proposition 5.2(e) (on an affine scheme the
tensor product of the modules attached to `M` and `N` is the module attached to `M ⊗ N`), citation
not checked against the text. -/
def ModulesTensorQuasicoherent : Prop :=
  ∀ {X : Scheme.{u}} (M N : X.Modules), M.IsQuasicoherent → N.IsQuasicoherent →
    (M ⊗ N).IsQuasicoherent

end HodgeLean.Foundations.Library.BaseChange.KoszulSplittingSteps
