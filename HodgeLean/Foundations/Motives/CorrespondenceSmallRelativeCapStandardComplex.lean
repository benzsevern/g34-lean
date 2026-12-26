/- CONTAINS MODIFIED CODE FOR g34-lean (2026), changed by Benjamin Severn. Source: https://github.com/Paul-Lez/HodgeConjecture at commit 2ead713179628a3c738197d5996f51c8a9c886ac; file Other/AlgebraicTopology/Singular/Cap/Simplicial.lean; capShortComplexHom and its middle component, adapted from chains to small relative chains. Original header: Copyright 2026 The Formal Conjectures Authors. Licensed under the Apache License, Version 2.0 (the "License"); you may not use this file except in compliance with the License. You may obtain a copy of the License at http://www.apache.org/licenses/LICENSE-2.0 Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and limitations under the License. -/ module

public import HodgeLean.Foundations.Motives.CorrespondenceSmallRelativeCapPositive

@[expose] public section

/-! # Actual cap on the standard small-relative short complexes
-/
noncomputable section
open CategoryTheory AlgebraicTopology.Singular HodgeLean.Adapters
namespace HodgeLean.Foundations.Motives
set_option maxHeartbeats 400000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

/-- Actual relative cap as a map between the original standard short complexes,
with the zero and positive target degrees both retained.
Source: Hatcher, Algebraic Topology, §3.3, descent of cap to homology. -/
def smallRelativeCapShortComplexHom (X : TopCat.{0}) (S T : Set X) (p q : ℕ)
    (u : RelativeCochain ℚ (TopPair.ofSubset (X := X) Sᶜ) p)
    (hu : relativeCoboundary ℚ (TopPair.ofSubset (X := X) Sᶜ) p u = 0) :
    (ccm14_smallRelativeComplex X S T).sc (p + q) ⟶
      ((relativeChainFunctor ℚ).obj (TopPair.ofSubset (X := X) Tᶜ)).sc q :=
  let K := ccm14_smallRelativeComplex X S T
  let L := (relativeChainFunctor ℚ).obj (TopPair.ofSubset (X := X) Tᶜ)
  match q with
  | 0 =>
      (K.isoSc' (p + 1) p ((ComplexShape.down ℕ).next p)
          (ChainComplex.prev ℕ p) rfl).hom ≫
        smallRelativeCapShortComplexHomZero X S T p u hu ≫
        (L.isoSc' 1 0 0 (ChainComplex.prev ℕ 0) ChainComplex.next_nat_zero).inv
  | q + 1 =>
      (K.isoSc' (p + (q + 2)) (p + (q + 1)) (p + q)
          (by rw [ChainComplex.prev]; omega)
          (by rw [show p + (q + 1) = (p + q) + 1 by omega,
            ChainComplex.next_nat_succ])).hom ≫
        smallRelativeCapShortComplexHomSucc X S T p q u hu ≫
        (L.isoSc' (q + 2) (q + 1) q
          (by rw [ChainComplex.prev]; omega) (ChainComplex.next_nat_succ q)).inv

/-- The middle component is the original actual cap on the original chain
quotient, with no scalar or sign adjustment in that component.
Source: Hatcher, Algebraic Topology, §3.3, cap boundary formula. -/
theorem smallRelativeCapShortComplexHom_middle (X : TopCat.{0}) (S T : Set X) (p q : ℕ)
    (u : RelativeCochain ℚ (TopPair.ofSubset (X := X) Sᶜ) p)
    (hu : relativeCoboundary ℚ (TopPair.ofSubset (X := X) Sᶜ) p u = 0) :
    (smallRelativeCapShortComplexHom X S T p q u hu).τ₂ =
      ModuleCat.ofHom (smallRelativeCap X S T p q u) := by
  cases q <;> simp [smallRelativeCapShortComplexHom, smallRelativeCapShortComplexHomZero,
    smallRelativeCapShortComplexHomSucc] <;> cat_disch

#print axioms smallRelativeCapShortComplexHom
#print axioms smallRelativeCapShortComplexHom_middle
end HodgeLean.Foundations.Motives
