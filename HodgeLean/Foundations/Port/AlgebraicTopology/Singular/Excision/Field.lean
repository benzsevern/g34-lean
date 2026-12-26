module

/- MODIFIED FOR g34-lean (2026) by Benjamin Severn. Original: https://github.com/Paul-Lez/HodgeConjecture at commit 2ead713179628a3c738197d5996f51c8a9c886ac; section marks changed. Ported from Paul-Lez/HodgeConjecture @ 2ead713, Other/AlgebraicTopology/Singular/Excision/Field.lean. -/
/-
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

public import HodgeConjecture.Lemmas.AlgebraicTopology.Singular.Excision.Field

@[expose] public section

open CategoryTheory CategoryTheory.Limits
open scoped Simplicial

noncomputable section

namespace AlgebraicTopology.Singular

variable {ι : Type} (X : TopCat.{0}) (U : ι → Set X)

/-- Rational small-chain inclusion induces an isomorphism on homology in every degree. -/
def coverSmallRationalSingularHomologyIso_of_openCover
    (hUopen : ∀ i, IsOpen (U i)) (hUcover : ⋃ i, U i = Set.univ) (n : ℕ) :
    (CoverSmallRationalSingularChainComplex X U).homology n ≅
      ((TopCat.toSSet.obj X).chainComplex (ModuleCat.of ℚ ℚ)).homology n :=
  (coverSmallRationalChainHomotopyEquiv_of_openCover X U hUopen hUcover).toHomologyIso n

lemma coverSmallRationalSingularHomologyIso_of_openCover_hom
    (hUopen : ∀ i, IsOpen (U i)) (hUcover : ⋃ i, U i = Set.univ) (n : ℕ) :
    (coverSmallRationalSingularHomologyIso_of_openCover X U hUopen hUcover n).hom =
      HomologicalComplex.homologyMap
        (coverSmallRationalSingularChainInclusion X U) n := by
  dsimp [coverSmallRationalSingularHomologyIso_of_openCover]
  change HomologicalComplex.homologyMap
      (coverSmallRationalChainHomotopyEquiv_of_openCover X U hUopen hUcover).hom n = _
  rw [coverSmallRationalChainHomotopyEquiv_of_openCover_hom]

end AlgebraicTopology.Singular
