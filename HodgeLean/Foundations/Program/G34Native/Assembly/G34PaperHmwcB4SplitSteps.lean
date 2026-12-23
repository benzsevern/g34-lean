module

public import HodgeLean.Foundations.Program.G34Native.Assembly.G34PaperHmwcContinuityDefs
import HodgeLean.Foundations.Library.Analytic.GAGALineCompletionSteps
import HodgeLean.Foundations.Library.Analytic.GAGALineIsomorphism
import HodgeLean.Foundations.Library.Families.SymmetricFlatLine
import HodgeLean.Foundations.Program.G34Native.Assembly.G34PaperHmwcB4ChernProofs
import HodgeLean.Foundations.Program.G34Native.Assembly.G34PaperHmwcB4SignProofs

/-! # B4 from the half-period comparison and line GAGA -/

public section

open AlgebraicGeometry CategoryTheory
open HodgeLean.Papers HodgeLean.Foundations.Program
open HodgeLean.Foundations.Curves.Picard.LineBundles
open HodgeLean.Foundations.LefschetzOneOne HodgeLean.Foundations.LefschetzOneOne.StageTwo
open HodgeLean.Foundations.Library.Analytic
open HodgeLean.Foundations.Library.Families
open scoped CategoryTheory.MonObj

namespace HodgeLean.Foundations.Program.G34Native.G34PaperHmwcContinuity.G34PaperHmwcB4SplitSteps

open BoundaryPeriodTorus

local notation "Λ" => weil_period_Lattice (Fin 4 ⊕ Fin 4)

/-- Marking coverage reduces graph sign detection to symmetric flat lines.
Source: G34 v1.5, `thm:transfer`, TeX lines 369–371 (checked against source);
Serre, *Géométrie algébrique et géométrie analytique* (1956), §3, no. 12, Theorem 2. -/
theorem graphLine_trivial_of_chern_zero_and_signs (m : wtr_Domain 4) :
    let X := (boundary_g34_universalFamily.univ m).X
    ∀ (L : Line X.left) (N : NormalizedInversion L ι[X].left η[X].left),
      rationalChernClass X
        (framePicardMap X (analyticLineClass X (AnalyticPullback.analytifiedLine X L))) = 0 →
      GraphSignValues m L N (fun _ : Λ ↦ (1 : ℂ)) → Nonempty (L.module ≅ unit X.left) := by
  intro X L N hchern hsign
  have hc := G34PaperHmwcB4ChernProofs.integralChernClass_zero_of_rationalChernClass_zero
    X (TopologicalSpace.dim X.left) _ hchern
  obtain ⟨e⟩ :=
    SymmetricFlatLine.analyticUnit_of_integralChernClass_zero_of_fixedLineAction_eq_refl X L N.iso hc
      (G34PaperHmwcB4SignProofs.fixedLineAction_eq_refl_of_graphSignValues m L N hsign)
  obtain ⟨f, _⟩ := exists_algebraicLineIso_of_analyticIso
    GAGALineCompletion.gagaLineGlobalSectionSurjectivity X L (trivialLine X.left)
    (e ≪≫ (trivialAnalyticComparison X).symm)
  exact ⟨f⟩

#print axioms graphLine_trivial_of_chern_zero_and_signs

end HodgeLean.Foundations.Program.G34Native.G34PaperHmwcContinuity.G34PaperHmwcB4SplitSteps
