/-
This file contains code copied or adapted from the upstream work named below. The code has been modified.

Upstream project: Stacks, https://github.com/AxiomMath/Stacks
Commit: c496df0d9beea9deaeabcea8492605f9a0a2313b
File: StacksFrontier/Algebra/Homology/MapBifunctorHomotopyEquiv.lean
  The upstream file, and the LICENSE file of the project, have no copyright line.
Licence: Apache License, Version 2.0 (see the file LICENSE).
-/
module

public import HodgeLean.Foundations.Motives.CorrespondenceTensorComplexMapIdentity

@[expose] public section

noncomputable section
open CategoryTheory CategoryTheory.Limits HomologicalComplex
namespace HodgeLean.Foundations.Motives
set_option maxHeartbeats 200000
set_option backward.isDefEq.respectTransparency false

/-- Totalization of an additive bifunctor preserves homotopy equivalences. -/
def tensorComplexHomotopyEquiv
    {C₁ C₂ D I₁ I₂ J : Type*} [Category* C₁] [Category* C₂] [Category* D]
    [Preadditive C₁] [Preadditive C₂] [Preadditive D]
    {c₁ : ComplexShape I₁} {c₂ : ComplexShape I₂}
    (F : C₁ ⥤ C₂ ⥤ D) [F.Additive] [∀ A, (F.obj A).Additive]
    (c : ComplexShape J) [DecidableEq J] [TotalComplexShape c₁ c₂ c]
    {K₁ L₁ : HomologicalComplex C₁ c₁} {K₂ L₂ : HomologicalComplex C₂ c₂}
    [HasMapBifunctor K₁ K₂ F c] [HasMapBifunctor L₁ L₂ F c]
    (e₁ : HomotopyEquiv K₁ L₁) (e₂ : HomotopyEquiv K₂ L₂) :
    HomotopyEquiv (mapBifunctor K₁ K₂ F c) (mapBifunctor L₁ L₂ F c) where
  hom := mapBifunctorMap e₁.hom e₂.hom F c
  inv := mapBifunctorMap e₁.inv e₂.inv F c
  homotopyHomInvId :=
    (Homotopy.ofEq (tensorComplexMap_comp F c _ _ _ _)).trans
      ((mapBifunctorMapHomotopy₁ e₁.homotopyHomInvId (e₂.hom ≫ e₂.inv) F c).trans
        ((mapBifunctorMapHomotopy₂ (𝟙 K₁) e₂.homotopyHomInvId F c).trans
          (Homotopy.ofEq (tensorComplexMap_id F c K₁ K₂))))
  homotopyInvHomId :=
    (Homotopy.ofEq (tensorComplexMap_comp F c _ _ _ _)).trans
      ((mapBifunctorMapHomotopy₁ e₁.homotopyInvHomId (e₂.inv ≫ e₂.hom) F c).trans
        ((mapBifunctorMapHomotopy₂ (𝟙 L₁) e₂.homotopyInvHomId F c).trans
          (Homotopy.ofEq (tensorComplexMap_id F c L₁ L₂))))

end HodgeLean.Foundations.Motives
