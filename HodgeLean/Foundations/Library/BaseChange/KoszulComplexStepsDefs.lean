module

public import HodgeLean.Foundations.Library.BaseChange.KoszulSplittingStepsDefs

/-! # One-step propositions under the projective Koszul splitting

Two steps whose conjunction gives `KoszulSplittingSteps.ProjectiveKoszulLocallySplit`
(`KoszulComplexAssembly.projectiveKoszulLocallySplit_of_complex`): the twisted coordinate Koszul
complex on standard projective space exists as a complex of modules that is contractible after
pullback to an open neighbourhood of every point; and a complex of quasi-coherent modules on a
scheme that is contractible near every point breaks, through its images, into short exact
sequences of quasi-coherent modules that split near every point.
-/

@[expose] public section

noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory
open Scheme.Modules BigOperators

attribute [local instance] MvPolynomial.gradedAlgebra
attribute [local instance] Abelian.hasFiniteBiproducts

namespace HodgeLean.Foundations.Library.BaseChange.KoszulComplexSteps

universe u

/-- On standard projective space over a field, the coordinate Koszul complex twisted by `d`, with
term `j` the biproduct of `C(n + 1, j)` copies of `𝒪(d + j)`, is a complex of modules whose pullback
to an open neighbourhood of every point is contractible on the terms `0, …, n + 1`: there are maps
`h j` from term `j + 1` back to term `j` with `δ 0 ≫ h 0 = 𝟙`,
`h j ≫ δ j + δ (j + 1) ≫ h (j + 1) = 𝟙` for `j < n`, and `h n ≫ δ n = 𝟙`. Source: Stacks Project
(2026), §15.28 (Koszul complexes; the Koszul complex on a sequence that generates the unit ideal is
homotopic to zero) and Lemma 36.16.2 (Tag 0BQS), citation not checked against the text; the
differential is the wedge with `Σ xₗ eₗ`, and on the standard chart `D₊(xₗ)` contraction with
`eₗ^* / xₗ` is the homotopy. -/
def ProjectiveKoszulComplexLocallyContractible : Prop :=
  ∀ {k : Type u} [Field k] (n d : ℕ),
    let K := fun j : ℕ => ⨁ fun _ : Fin (Nat.choose (n + 1) j) =>
      (ProjSpace.twistingSheaf k n).tensorPow (d + j)
    ∃ δ : ∀ j : ℕ, K j ⟶ K (j + 1), (∀ j, δ j ≫ δ (j + 1) = 0) ∧
      ∀ y : Proj (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) k),
        ∃ U : (Proj (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) k)).Opens, y ∈ U ∧
          ∃ h : ∀ j : ℕ, (Scheme.Modules.pullback U.ι).obj (K (j + 1)) ⟶
              (Scheme.Modules.pullback U.ι).obj (K j),
            (Scheme.Modules.pullback U.ι).map (δ 0) ≫ h 0 = 𝟙 _ ∧
            (∀ j < n, h j ≫ (Scheme.Modules.pullback U.ι).map (δ j) +
                (Scheme.Modules.pullback U.ι).map (δ (j + 1)) ≫ h (j + 1) = 𝟙 _) ∧
            h n ≫ (Scheme.Modules.pullback U.ι).map (δ n) = 𝟙 _

/-- A complex `K 0 → K 1 → ⋯` of quasi-coherent modules on a scheme whose pullback to an open
neighbourhood of every point is contractible on the terms `0, …, n + 1` breaks into short exact
sequences `0 → W i → K (i + 1) → W (i + 1) → 0` of quasi-coherent modules for `i < n`, each split
after pullback to an open neighbourhood of every point, with `W 0 ≅ K 0` and `W n ≅ K (n + 1)`.
Source: Weibel, An Introduction to Homological Algebra (1994), §1.4 (a contractible complex is split
exact), and Stacks Project (2026), §17.3 (exactness of a sequence of modules is local), citation not
checked against the text; `W i` is the image of `δ i`, quasi-coherent as the kernel of a map of
quasi-coherent modules. -/
def LocallyContractibleComplexSplits : Prop :=
  ∀ {X : Scheme.{u}} (n : ℕ) (K : ℕ → X.Modules) (δ : ∀ j : ℕ, K j ⟶ K (j + 1)),
    (∀ j, δ j ≫ δ (j + 1) = 0) →
    (∀ j, SheafOfModules.IsQuasicoherent (R := X.ringCatSheaf) (K j)) →
    (∀ x : X, ∃ U : X.Opens, x ∈ U ∧
      ∃ h : ∀ j : ℕ, (Scheme.Modules.pullback U.ι).obj (K (j + 1)) ⟶
          (Scheme.Modules.pullback U.ι).obj (K j),
        (Scheme.Modules.pullback U.ι).map (δ 0) ≫ h 0 = 𝟙 _ ∧
        (∀ j < n, h j ≫ (Scheme.Modules.pullback U.ι).map (δ j) +
            (Scheme.Modules.pullback U.ι).map (δ (j + 1)) ≫ h (j + 1) = 𝟙 _) ∧
        h n ≫ (Scheme.Modules.pullback U.ι).map (δ n) = 𝟙 _) →
    ∃ W : ℕ → X.Modules, Nonempty (W 0 ≅ K 0) ∧ Nonempty (W n ≅ K (n + 1)) ∧
      ∀ i < n, ∃ T : ShortComplex X.Modules, T.ShortExact ∧
        SheafOfModules.IsQuasicoherent (R := X.ringCatSheaf) T.X₁ ∧
        SheafOfModules.IsQuasicoherent (R := X.ringCatSheaf) T.X₂ ∧
        SheafOfModules.IsQuasicoherent (R := X.ringCatSheaf) T.X₃ ∧
        Nonempty (T.X₁ ≅ W i) ∧ Nonempty (T.X₂ ≅ K (i + 1)) ∧ Nonempty (T.X₃ ≅ W (i + 1)) ∧
        ∀ y : X, ∃ U : X.Opens, y ∈ U ∧
          Nonempty ((T.map (Scheme.Modules.pullback U.ι)).Splitting)

end HodgeLean.Foundations.Library.BaseChange.KoszulComplexSteps
