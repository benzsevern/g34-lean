/- MODIFIED FOR g34-lean (2026) by Benjamin Severn. Original: https://github.com/Paul-Lez/HodgeConjecture at commit 2ead713179628a3c738197d5996f51c8a9c886ac; changed to build with Lean v4.36.0.
Copyright 2026 The Formal Conjectures Authors.

Licensed under the Apache License, Version 2.0 (the "License");
you may not use this file except in compliance with the License.
You may obtain a copy of the License at

    https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software
distributed under the License is distributed on an "AS IS" BASIS,
WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
See the License for the specific language governing permissions and
limitations under the License.
-/
module

public import HodgeConjecture.Lemmas.AlgebraicTopology.Support.CohomologyFlasqueModel
public import HodgeConjecture.Lemmas.AlgebraicGeometry.Cohomology.SupportedInjectiveModel
public import HodgeConjecture.Definitions.AlgebraicGeometry.Cohomology.AmbientInjectiveResolution
public import HodgeConjecture.Definitions.AlgebraicGeometry.Cohomology.SupportedSingularModel
public import HodgeConjecture.Definitions.AlgebraicTopology.Sheaf.OpenRestrictedLowestCohomology
public import HodgeConjecture.Definitions.AlgebraicTopology.Support.SingularCohomologySheafComparison

import HodgeConjecture.Mathlib.Algebra.Homology.Notation

/-!
# Cohomology of the analytic space with support in a closed set

`H^n_Z(X(ℂ); K)` is the sheaf cohomology of `X(ℂ)` with support in the closed set `Z` and
coefficients in the constant sheaf `K`. Forgetting the support lands in `H^n(X(ℂ); K)`. With
rational coefficients it is compared with the sheafified relative singular cohomology.
-/

@[expose] public noncomputable section

open CategoryTheory Limits TopologicalSpace Opposite
open AlgebraicTopology.Singular

namespace AlgebraicGeometry.ComplexPoint

open Point

variable (K : Type) [Field K] (X : Over (Spec ↧ℂ))

set_option quotPrecheck false in
/-- `H_[Z]^n(X; K)` is the sheaf cohomology of the analytic space `X(ℂ)` with support in the closed
set `Z ⊆ X(ℂ)` and coefficients in the constant sheaf `K`, in degree `n`. -/
scoped notation:max "H_[" Z "]^" n:max "(" X "; " K ")" =>
  TopCat.Sheaf.supportH.{0, 0} (TopCat.of (ComplexPoint X)) Z
    ((TopCat.Sheaf.constantFunctor (TopCat.of (ComplexPoint X))).obj (AddCommGrpCat.of K)) n

variable (Z : Closeds (ComplexPoint X))

set_option maxHeartbeats 400000 in
/-- `H^n_Z(X(ℂ); K) → H^n(X(ℂ); K)`, forgetting the support. -/
def forgetSupport (n : ℕ) : H_[Z]^n(X; K) →+ H^n(X; K) := by
  let F := (TopCat.Sheaf.constantFunctor (TopCat.of (ComplexPoint X))).obj (AddCommGrpCat.of K)
  change TopCat.Sheaf.supportH.{0, 0} (TopCat.of (ComplexPoint X)) Z F n →+
    CategoryTheory.Sheaf.H.{0} F n
  exact TopCat.Sheaf.supportH.forget.{0, 0} (X := TopCat.of (ComplexPoint X)) Z F n

set_option maxHeartbeats 400000 in
/-- Forgetting the support `X(ℂ)` itself is injective. -/
lemma forgetSupport_injective_of_eq_top (hZ : Z = ⊤) (n : ℕ) :
    Function.Injective (forgetSupport K X Z n) := by
  have hW : Z.compl = ⊥ := by rw [hZ]; ext; simp
  let F := (TopCat.Sheaf.constantFunctor (TopCat.of (ComplexPoint X))).obj (AddCommGrpCat.of K)
  change Function.Injective (TopCat.Sheaf.supportH.forget.{0, 0}
    (X := TopCat.of (ComplexPoint X)) Z F n)
  exact (Sheaf.H'.addEquivTerminal.{0, 0, 0}
    (J := Opens.grothendieckTopology (TopCat.of (ComplexPoint X)))
    (isTerminalTop : IsTerminal (⊤ : Opens (TopCat.of (ComplexPoint X)))) F n).injective.comp
    (TopCat.Sheaf.relH.forget_injective_of_eq_bot.{0, 0} (TopCat.of (ComplexPoint X)) F
      (homOfLE (le_top : Z.compl ≤ ⊤)) hW n)

section Rational

variable [IsIntegral X.left] [Smooth X.hom] [IsProjective X.hom]

/-- If the lower relative cohomology sheaves with support in `S` vanish, this identifies
`H_[S]^n(X; ℚ)` with the global sections of `𝓗_[S]^n(X; ℚ)`. -/
def rationalSupportAddEquivSupportedGlobalSheafSection
    (S : Closeds (ComplexPoint X)) (n : ℕ)
    (hH : ∀ j : ℕ, j < n → IsZero (𝓗_[S]^j(TopCat.of (ComplexPoint X); ℚ))) :
  H_[S]^n(X; ℚ) ≃+
      (𝓗_[S]^n(TopCat.of (ComplexPoint X); ℚ)).presheaf.obj (op ⊤) :=
  rationalSupportAddEquivSupportedRelativeCohomologySheafSection X S n hH

end Rational

end AlgebraicGeometry.ComplexPoint

end
