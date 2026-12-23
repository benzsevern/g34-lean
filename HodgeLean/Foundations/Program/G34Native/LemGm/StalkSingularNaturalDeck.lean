module

public import HodgeLean.Foundations.Program.G34Native.LemGm.StalkSingularNatural

@[expose] public section

/-!
# The deck action on the natural stalk identification, reduced to one fibre-class identity

PAPER: weil-qsqrt3-v1.5.tex, §8.1, Lemma `lem:gm`, l.466-473 (the stalk of `R¹a_*K` at `b` is `H¹(C_b; K)`, with `G`
acting through the deck maps). The statement `actualStalkSingular_deck b g r : actualStalkSingular b (MonoidAlgebra.of ℚ
G g • r) = cohomologyMap ℚ 1 (curveDeckHom b g⁻¹) (actualStalkSingular b r)`; the same statement with
`actualStalkSingular` read through κ.

* `ActualStalkSingularNaturalDeck`: the deck statement for `actualStalkSingularNatural`, as a
  `Prop`.
* `fibreDeckMap b g`: the self-map of the fibre `a⁻¹(b)` matching the deck map `curveDeckHom b g⁻¹` of `C_b` under the
  fibre homeomorphism (a definition, no choice).
* `ActualFibreClassDeckAt b g`, `ActualFibreClassDeck`: **the named missing statement** (unit G3b-B read on fibre
  classes): the deck action of `g` on the stalk `𝓡_b`, read on fibre classes (`StalkSingularNatural.fibreClassEquiv`),
  is the ported pullback map along `fibreDeckMap b g`.
* `actualStalkSingularNaturalDeck_of_fibreClassDeck`: that statement from the fibre-class identity, through
  `actualStalkSingularNatural_deck`.
* `actualFibreClassDeckAt_one`: the missing statement holds at `g = 1` (joint witness).

What `ActualFibreClassDeck` needs (not built here): unit G3b-B (the `ℚ[G]`-structure of `𝓡` against g3b1b's `deckEnd`
for the deck homeomorphisms of the compact family, through C8's `gm_underlying_iso_deck` and G0's
`complementPushforwardEmptyIso`) and g3b1b's `FibreDeckIdentity`; with them, `DeckPullbackConstants.fibreDerivedPullback_eq`
and `higherDirectImageStalkDeckDerived_iff` give the fibre side in the form stated here.
-/

noncomputable section

open CategoryTheory TopologicalSpace Opposite HodgeLean.Foundations.Program
open HodgeLean.Foundations.Library.SheafLocalSystem
open HodgeLean.Foundations.Library.HigherDirectImage
open HodgeLean.Topology.RationalSheafDerivedComparison

namespace HodgeLean.Foundations.Program.G34Native.LemGm

open MarkedCompactTotal (printedCommonWindowFamily)

set_option quotPrecheck false in
local notation "𝓡" => ((TopCat.Sheaf.pushforward (ModuleCat.{0} (MonoidAlgebra ℚ PrintedReflectionGroup))
  actualBaseProjHom).rightDerived 1).obj (actualDeckStructure ℚ).sheaf

attribute [local instance] CompactParabolicFamily.curve_locallyPathConnectedSpace
attribute [local instance] StalkSingularChart.base_locallyPathConnectedSpace

/-- The self-map of the fibre `a⁻¹(b)` matching the deck map `curveDeckHom b g⁻¹` of `C_b` under G3's fibre
homeomorphism `fibreIso b : C_b ≅ a⁻¹(b)`.
Source: `StalkSingular.fibreIso`, `curveDeckHom` (definitions). -/
def fibreDeckMap (b : boundary_punctured 17) (g : PrintedReflectionGroup) :
    TopCat.of ↥(StalkSingular.actualFibre b) ⟶ TopCat.of ↥(StalkSingular.actualFibre b) :=
  (StalkSingular.fibreIso b).inv ≫ curveDeckHom b g⁻¹ ≫ (StalkSingular.fibreIso b).hom

/-- `fibreDeckMap b g` matches `curveDeckHom b g⁻¹` under the fibre homeomorphism.
Source: Mathlib `CategoryTheory.Iso.hom_inv_id_assoc`. -/
theorem curveDeckHom_comp_fibreIso (b : boundary_punctured 17) (g : PrintedReflectionGroup) :
    curveDeckHom b g⁻¹ ≫ (StalkSingular.fibreIso b).hom = (StalkSingular.fibreIso b).hom ≫ fibreDeckMap b g :=
  (Iso.hom_inv_id_assoc _ _).symm

/-- At `g = 1` the fibre deck map is the identity.
Source: `curveDeckHom_one`; Mathlib `CategoryTheory.Iso.inv_hom_id`. -/
theorem fibreDeckMap_one (b : boundary_punctured 17) :
    fibreDeckMap b 1 = 𝟙 (TopCat.of ↥(StalkSingular.actualFibre b)) := by
  unfold fibreDeckMap
  rw [inv_one, curveDeckHom_one, Category.id_comp, Iso.inv_hom_id]

/-- **The deck statement**: `actualStalkSingularNatural` intertwines the deck action of
`G` on the stalk `𝓡_b` with singular pullback along the inverse deck map of `C_b`.
Source: weil-qsqrt3 v1.5 (`weil-qsqrt3-v1.5.tex`), §8.1, Lemma `lem:gm`, TeX l.466-473 (`G` acts on `H¹(C_b; K)`
through the deck maps; checked against source). -/
def ActualStalkSingularNaturalDeck : Prop :=
  ∀ (b : boundary_punctured 17) (g : PrintedReflectionGroup) (r : ToType ((𝓡).presheaf.stalk b)),
    actualStalkSingularNatural b (MonoidAlgebra.of ℚ PrintedReflectionGroup g • r) =
      AlgebraicTopology.Singular.cohomologyMap ℚ 1 (curveDeckHom b g⁻¹) (actualStalkSingularNatural b r)

/-- **The missing statement at `b` and `g` (unit G3b-B on fibre classes).** The deck action of `g` on the stalk `𝓡_b`,
read on fibre classes `𝓡_b ≃+ R¹Γ(a⁻¹(b), ℚ)`, is the ported pullback map along `fibreDeckMap b g`.
Source: weil-qsqrt3 v1.5 (`weil-qsqrt3-v1.5.tex`), §8.1, Lemma `lem:gm`, TeX l.466-473 (checked against source); The
Stacks Project (2026 online edition), Tag 09V5 (proper base change; checked against source in F1's port). -/
def ActualFibreClassDeckAt (b : boundary_punctured 17) (g : PrintedReflectionGroup) : Prop :=
  ∀ r : ToType ((𝓡).presheaf.stalk b),
    StalkSingularNatural.fibreClassEquiv b (MonoidAlgebra.of ℚ PrintedReflectionGroup g • r) =
      Stacks.Cohomology.SpectralLimit.derivedCohomologyMap (fibreDeckMap b g) (constantsFMap (fibreDeckMap b g))
        ⊤ ⊤ le_top 1 (StalkSingularNatural.fibreClassEquiv b r)

/-- **The missing statement (unit G3b-B on fibre classes)**, at every point and every group element.
Source: weil-qsqrt3 v1.5 (`weil-qsqrt3-v1.5.tex`), §8.1, Lemma `lem:gm`, TeX l.466-473 (checked against source). -/
def ActualFibreClassDeck : Prop :=
  ∀ (b : boundary_punctured 17) (g : PrintedReflectionGroup), ActualFibreClassDeckAt b g

set_option maxRecDepth 8000 in
/-- **The deck statement at `b` and `g`, from the fibre-class identity there**: `actualStalkSingularNatural_deck`
at `g⁻¹`, `dT = fibreDeckMap b g` and `r' = g • r`.
Source: `actualStalkSingularNatural_deck`, `curveDeckHom_comp_fibreIso`. -/
theorem actualStalkSingularNatural_deck_of_fibreClassDeckAt (b : boundary_punctured 17) (g : PrintedReflectionGroup)
    (H : ActualFibreClassDeckAt b g) (r : ToType ((𝓡).presheaf.stalk b)) :
    actualStalkSingularNatural b (MonoidAlgebra.of ℚ PrintedReflectionGroup g • r) =
      AlgebraicTopology.Singular.cohomologyMap ℚ 1 (curveDeckHom b g⁻¹) (actualStalkSingularNatural b r) :=
  actualStalkSingularNatural_deck b g⁻¹ (fibreDeckMap b g) (curveDeckHom_comp_fibreIso b g) r _ (H r)

set_option maxRecDepth 8000 in
/-- **The deck statement from the fibre-class identity.** Source:
`actualStalkSingularNatural_deck_of_fibreClassDeckAt`. -/
theorem actualStalkSingularNaturalDeck_of_fibreClassDeck (H : ActualFibreClassDeck) :
    ActualStalkSingularNaturalDeck :=
  fun b g r ↦ actualStalkSingularNatural_deck_of_fibreClassDeckAt b g (H b g) r

/-- At `g = 1` the ported pullback map along the fibre deck map is the identity: `constantsFMap` of the identity is the
identity (`constantRestriction_id`) and the pullback map along the identity is the identity.
Source: `fibreDeckMap_one`; `DerivedChartMove.derivedCohomologyMap_constantsFMap_congr`,
`DerivedChartMove.constantsFMap_eq_constantRestriction`; HC `TopCat.Sheaf.constantRestriction_id`; ported
`Stacks.Cohomology.SpectralLimit.derivedCohomologyMap_id`. -/
theorem derivedCohomologyMap_fibreDeckMap_one (b : boundary_punctured 17) :
    Stacks.Cohomology.SpectralLimit.derivedCohomologyMap (fibreDeckMap b 1)
      (constantsFMap (fibreDeckMap b 1)) ⊤ ⊤ le_top 1 = 𝟙 _ :=
  (DerivedChartMove.derivedCohomologyMap_constantsFMap_congr (fibreDeckMap_one b) 1).trans
    ((congrArg (fun φ ↦ Stacks.Cohomology.SpectralLimit.derivedCohomologyMap
        (𝟙 (TopCat.of ↥(StalkSingular.actualFibre b))) φ ⊤ ⊤ le_top 1)
      ((DerivedChartMove.constantsFMap_eq_constantRestriction _).trans
        (TopCat.Sheaf.constantRestriction_id _ _))).trans
      (Stacks.Cohomology.SpectralLimit.derivedCohomologyMap_id ⊤ le_top 1))

set_option maxRecDepth 8000 in
/-- **The missing statement holds at `g = 1`**: `1 • r = r`, and the ported pullback map along the fibre deck map at
`g = 1` is the identity.
Source: Mathlib `map_one`, `one_smul`; `derivedCohomologyMap_fibreDeckMap_one`. -/
theorem actualFibreClassDeckAt_one (b : boundary_punctured 17) : ActualFibreClassDeckAt b 1 := fun r ↦ by
  have hs : MonoidAlgebra.of ℚ PrintedReflectionGroup 1 • r = r := by rw [map_one, one_smul]
  exact (congrArg (StalkSingularNatural.fibreClassEquiv b) hs).trans
    (congrArg (fun m ↦ m (StalkSingularNatural.fibreClassEquiv b r)) (derivedCohomologyMap_fibreDeckMap_one b)).symm

end HodgeLean.Foundations.Program.G34Native.LemGm
