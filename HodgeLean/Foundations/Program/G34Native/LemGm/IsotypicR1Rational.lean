module

public import HodgeLean.Foundations.Program.G34Native.LemGm.Deck
public import HodgeLean.Foundations.Library.SheafLocalSystem.UniquelyDivisibleSheaf

@[expose] public section

/-! # The rational structure on the degree-one deck multiplicity -/

noncomputable section

open CategoryTheory HodgeLean.Foundations.Program
open HodgeLean.Foundations.Library.HigherDirectImage
open HodgeLean.Foundations.Library.SheafLocalSystem
open scoped ModuleCat.Algebra

namespace HodgeLean.Foundations.Program.G34Native.LemGm

local notation "R" => MonoidAlgebra ℚ PrintedReflectionGroup
local notation "Y" => TopCat.of (boundary_punctured 17)
set_option quotPrecheck false in
local notation "𝓡" => ((TopCat.Sheaf.pushforward (ModuleCat.{0} R)
  actualBaseProjHom).rightDerived 1).obj (actualDeckStructure ℚ).sheaf
set_option quotPrecheck false in
local notation "M[" V "]" => (isotypicHomSheaf R V Y).obj 𝓡

/-- Nonzero natural multiples of the identity on the degree-one deck multiplicity are invertible.
On each open the `ℚ`-action on the group of `ℚ[G]`-linear maps is induced by the central scalars
on the target module.
Source: G34 v1.5 (`weil-qsqrt3-v1.5.tex`), §8.1, proof of Lemma 8.1 `lem:gm`, TeX l. 472
(the degree-one multiplicity, checked against source); `ParabolicLocalSystemProofs.isIso_nsmul_sheaf`. -/
theorem isotypicR1_isIso_nsmul (V : Type) [AddCommGroup V] [Module R V]
    (n : ℕ) (hn : n ≠ 0) : IsIso (n • 𝟙 M[V]) := by
  refine ParabolicLocalSystemProofs.isIso_nsmul_sheaf M[V] n fun U ↦ ?_
  let W : ModuleCat.{0} R := (𝓡).obj.obj U
  let Q : ModuleCat.{0} ℚ := ModuleCat.of ℚ (ModuleCat.of R V ⟶ W)
  exact ParabolicLocalSystemProofs.isIso_nsmul_forget₂ Q n hn

/-- The rational sheaf presenting the degree-one deck multiplicity as an abelian sheaf.
Source: G34 v1.5 (`weil-qsqrt3-v1.5.tex`), §8.1, Lemma 8.1 `lem:gm` (i), TeX l. 468
(the multiplicity local system, checked against source); `UniquelyDivisibleSheaf.ratSheafIso`,
`isotypicHomSheafSelfIso`. -/
def isotypicR1_ratStructure (V : Type) [AddCommGroup V] [Module R V] :
    SheafModuleStructure ℚ M[V] where
  sheaf := UniquelyDivisibleSheaf.ratSheaf M[V] (isotypicR1_isIso_nsmul V)
  underlyingIso := isotypicHomSheafSelfIso ℚ Y _ ≪≫
    UniquelyDivisibleSheaf.ratSheafIso M[V] (isotypicR1_isIso_nsmul V)

end HodgeLean.Foundations.Program.G34Native.LemGm

#print axioms HodgeLean.Foundations.Program.G34Native.LemGm.isotypicR1_isIso_nsmul
#print axioms HodgeLean.Foundations.Program.G34Native.LemGm.isotypicR1_ratStructure
