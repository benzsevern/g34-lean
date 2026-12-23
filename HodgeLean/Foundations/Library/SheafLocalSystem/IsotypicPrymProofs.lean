module

public import HodgeLean.Foundations.Library.SheafLocalSystem.FibreIdentification
public import HodgeLean.Foundations.Library.SheafLocalSystem.IsotypicStalk
public import HodgeLean.Foundations.Library.SheafLocalSystem.IsotypicPrymDefs
public import HodgeLean.Foundations.Library.SheafLocalSystem.OfLocallyConstant
public import HodgeLean.Foundations.Library.SheafSingular.ManifoldComparisonDefs
public import HodgeLean.Foundations.Library.SheafLocalSystem.HomeomorphCohomology
public import HodgeLean.Ported.Stacks.Weil.Topology.Sheaves.Cohomology.ProperBaseChangeAbelian
public import HodgeLean.Foundations.Program.G34Native.LemGm.Deck
public import HodgeLean.Foundations.Program.G34Native.PrymCohomologyDefs
import HodgeLean.Foundations.Program.G34Native.LemGm.ActualDeckEndStalk
import HodgeLean.Foundations.Program.G34Native.LemGm.StalkSingularFibreDeck

@[expose] public section

/-!
# Unit C17: proofs

PAPER: weil-qsqrt3-v1.5.tex §8.1, lem:gm l.466-473 (the σ-part of `R¹a_*K` as a local system on `B`).
Paper silent on the comparison steps; standard sources: proper base change (Iversen,
Cohomology of Sheaves, VII.1) and sheaf ≅ singular cohomology on manifolds (Bredon, Sheaf Theory
III), citation not checked against the text.

The steps (the flatness step, `fibreIdentification_transport`, is in the module
`FibreIdentification`):
* `higherDirectImage_constants_stalk_singular_aux` (fibre identification by proper base change and
  unit C18): the stalk of `R^q f_* ℚ` at `y` is the singular cohomology of the fibre (filled);
* `isotypicHomSheaf_stalk_aux` (the σ-projection commutes with stalks; filled in `IsotypicStalk`);
* `isotypicR1_fibreIdentification_aux` (the assembly at the actual printed family; filled): it is
  `ActualDeckEndStalk.isotypicR1_fibreIdentification_of_fibreDeckIdentity` (unit G3b-B at the hinge)
  applied to g3b1b's fibre identity `StalkSingularFibreDeck.actualFibreDeckIdentityAt` for every `b`
  and `g`. Both modules are imported privately: the body needs them, the statements do not.
-/

noncomputable section

open CategoryTheory Opposite TopologicalSpace HodgeLean.Foundations.Program
open HodgeLean.Foundations.Library.Families.CompactChartContinuation
open HodgeLean.Foundations.Library.HigherDirectImage
open HodgeLean.Foundations.Program.G34Native

namespace HodgeLean.Foundations.Library.SheafLocalSystem

namespace IsotypicPrymProofs

open MarkedCompactTotal (printedCommonWindowFamily)

/-- Proper base change at `y` followed by unit C18. -/
theorem higherDirectImage_constants_stalk_singular_aux {E : Type} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] {X Y : TopCat.{0}} (f : X ⟶ Y)
    (hf : IsProperMap (f.hom : X → Y)) (hsep : IsSeparatedMap (f.hom : X → Y)) (y : Y)
    [ChartedSpace E ↥(TopologicalSpace.ProperBaseChange.fiber f y)]
    [T2Space ↥(TopologicalSpace.ProperBaseChange.fiber f y)] (q : ℕ) :
    Nonempty (ToType (((Stacks.Topology.pushforwardSheafFunctor f).rightDerived q ⋙
        Stacks.Topology.sheafStalkFunctor y).obj
          (HodgeLean.Topology.RationalSheafComparison.constants X)) ≃+
      AlgebraicTopology.Singular.Cohomology ℚ
        (TopCat.of ↥(TopologicalSpace.ProperBaseChange.fiber f y)) q) := by
  haveI : CompactSpace ↥(TopologicalSpace.ProperBaseChange.fiber f y) :=
    isCompact_iff_compactSpace.mp (hf.isCompact_preimage isCompact_singleton)
  have e₁ := TopologicalSpace.ProperBaseChange.higherDirectImageStalkIsoSheafH hf hsep y q
    (HodgeLean.Topology.RationalSheafComparison.constants X)
  have α := HodgeLean.Topology.RationalSheafComparison.pullbackConstantsIso
    (Stacks.subsetInclusion X (TopologicalSpace.ProperBaseChange.fiber f y)) (AddCommGrpCat.of ℚ)
  have e₃ := SheafSingular.sheafH_constant_equiv_singular (E := E)
    (TopCat.of ↥(TopologicalSpace.ProperBaseChange.fiber f y)) q
  have e₂ := AddEquiv.ofBijective _ (HomeomorphCohomology.H_map_bijective_of_iso α q)
  letI := HodgeLean.Topology.RationalSheafComparison.cohomologyModule
    (TopCat.of ↥(TopologicalSpace.ProperBaseChange.fiber f y)) q
  have e₃' := e₃.toAddEquiv
  have e₁' := e₁.addCommGroupIsoToAddEquiv
  exact ⟨(e₁'.trans e₂).trans e₃'⟩

/-- `Hom_R(V, –)` commutes with stalks for a finitely presented `V` (filled in `IsotypicStalk`). -/
theorem isotypicHomSheaf_stalk_aux {R : Type} [Ring R] (V : Type) [AddCommGroup V] [Module R V]
    [Module.FinitePresentation R V] {X : TopCat.{0}} (𝓜 : TopCat.Sheaf (ModuleCat.{0} R) X)
    (x : X) :
    Nonempty ((TopCat.Presheaf.stalkFunctor AddCommGrpCat.{0} x).obj
        ((isotypicHomSheaf R V X).obj 𝓜).presheaf ≅
      (isotypicHom R V).obj ((TopCat.Presheaf.stalkFunctor (ModuleCat.{0} R) x).obj 𝓜.presheaf)) :=
  IsotypicStalk.stalk_iso V 𝓜 x

/-- The σ-part of `R¹a_*ℚ` at the actual printed family is fibrewise identified with
`prymCohomology`: `ActualDeckEndStalk.isotypicR1_fibreIdentification_of_fibreDeckIdentity` with
g3b1b's fibre identity at the hinge, `StalkSingularFibreDeck.actualFibreDeckIdentityAt b g`, for
every `b` and `g`. -/
theorem isotypicR1_fibreIdentification_aux
    (walks : HasWalks (compactDeck (printedCommonWindowFamily
      MarkedFullBaseGlobalSheet.global_projection_isCoveringMap
      MarkedCompactTotal.printed_fibre_monodromy_agreement_actual)))
    (V : Type) [AddCommGroup V] [Module (MonoidAlgebra ℚ PrintedReflectionGroup) V]
    (hV : RationalSigmaModule V)
    (𝓐 : LemGm.SheafModuleStructure ℚ
      ((isotypicHomSheaf (MonoidAlgebra ℚ PrintedReflectionGroup) V
        (TopCat.of (boundary_punctured 17))).obj
        (((TopCat.Sheaf.pushforward (ModuleCat.{0} (MonoidAlgebra ℚ PrintedReflectionGroup))
          LemGm.actualBaseProjHom).rightDerived 1).obj (LemGm.actualDeckStructure ℚ).sheaf))) :
    Nonempty (FibreIdentification 𝓐.sheaf
      (PrymCohomology.prymCohomology MarkedFullBaseGlobalSheet.global_projection_isCoveringMap
        MarkedCompactTotal.printed_fibre_monodromy_agreement_actual walks)) :=
  LemGm.ActualDeckEndStalk.isotypicR1_fibreIdentification_of_fibreDeckIdentity
    (fun b g ↦ LemGm.StalkSingularFibreDeck.actualFibreDeckIdentityAt b g) walks V hV 𝓐

end IsotypicPrymProofs

end HodgeLean.Foundations.Library.SheafLocalSystem
