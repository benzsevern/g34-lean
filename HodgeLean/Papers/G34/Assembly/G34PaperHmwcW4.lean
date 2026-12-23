module

public import HodgeLean.Papers.G34.Assembly.G34PaperHmwcW4Checks
public import HodgeLean.Foundations.Program.G34Native.Assembly.G34PaperHmwcFromInputs
import HodgeLean.Foundations.Library.Hilbert.ProjectivePrimeHilbertFamily

/-! # G34 HMWC at the W4 target

Implication from the seven paper-family inputs and W4's sheaf and Corollary 4.7 inputs
at one resolution datum. The projective fibre test-family statement supplies incidence.
-/

public noncomputable section

attribute [local instance 100] LieRing.ofAssociativeRing

open AlgebraicGeometry AlgebraicGeometry.ComplexPoint CategoryTheory CategoryTheory.Limits MvPolynomial Set
open HodgeLean.Papers HodgeLean.RealDefs HodgeLean.Foundations
open HodgeLean.Foundations.Algebraic HodgeLean.Foundations.Library.Hilbert
open HodgeLean.Foundations.WeilPower HodgeLean.Foundations.Symplectic
open HodgeLean.Adapters HodgeLean.Foundations.Analytic HodgeLean.Foundations.Singular
open scoped CategoryTheory.MonObj TensorProduct ContDiff Manifold BigOperators UpperHalfPlane
open Filter Topology
open HodgeLean.Foundations.Program
open HodgeLean.Foundations.Library.Hurwitz
open HodgeLean.Foundations.Program.G34Native
open HodgeLean.Foundations.Library.HigherDirectImage HodgeLean.Foundations.Library.SheafLocalSystem

open HodgeLean.Papers.G34 NeronModelInfra GoodReductionJacobian
open HodgeLean.Foundations.Library.Families.WeilModuli

namespace HodgeLean.Foundations.Program.G34Native.G34PaperHmwc

open G34PaperModuli LemGm

local notation "B" => wtr_Domain 4
local notation "origin" => (Subtype.mk 0 (wtr_zero_mem 4) : B)
local notation "F" => boundary_g34_universalFamily
local notation "E" => (Fin (4 ^ 2) → ℂ)
local notation "Base" => (Fin 17 → ℂ)
local notation "Prym" => markedPrintedGeometricPrymFamily.toPrymFamily
local notation "SlitPatch" => (marked_smoothing_domain retainedSmoothingW : Set Base)
local notation "CSpec" => Spec (CommRingCat.of ℂ)

set_option maxRecDepth 4096 in
/-- Apply W4 to the single marked resolution datum returned by the paper-family inputs.
Source: G34 v1.5, §6, Lemma 6.1 and Theorem A (checked against source). -/
theorem hmwc_feeds_w4 (n : ℕ) (hn : 3 ≤ n)
    (exists_finiteWeilModel : FiniteWeilModelInput)
    (exists_markedRoute : MarkedRouteInput)
    (continuous_weilClassifyingMap_at_markedRoute : WeilContinuityInput)
    (exists_paperHilbertSpaces : PaperHilbertSpacesInput)
    (exists_resolvedHilbertWords : ResolvedHilbertWordsInput)
    (flatHilbertSlotFamily : FlatHilbertSlotFamilyInput)
    (wordClass_transportFrame : WordClassTransportInput)
    (V : Type) [AddCommGroup V] [Module (MonoidAlgebra ℚ PrintedReflectionGroup) V]
    [Module.Finite (MonoidAlgebra ℚ PrintedReflectionGroup) V] (hV : RationalSigmaModule V)
    (𝓐 : SheafModuleStructure ℚ
      ((isotypicHomSheaf (MonoidAlgebra ℚ PrintedReflectionGroup) V
        (TopCat.of (boundary_punctured 17))).obj
        (((TopCat.Sheaf.pushforward (ModuleCat.{0} (MonoidAlgebra ℚ PrintedReflectionGroup))
          actualBaseProjHom).rightDerived 1).obj (actualDeckStructure ℚ).sheaf)))
    (L' : TopCat.Sheaf AddCommGrpCat.{0}
      ((TopologicalSpace.Opens.toTopCat (TopCat.of (boundary_punctured 17 × OnePoint ℂ))).obj
        ConnectedPuncturedActual.actualBranchFree))
    (eL : (TopCat.Sheaf.pullback AddCommGrpCat.{0}
        ConnectedPuncturedActual.actualBranchFree.inclusion').obj
        ((isotypicHomSheaf (MonoidAlgebra ℚ PrintedReflectionGroup) V _).obj
          (actualDeckStructure ℚ).sheaf) ≅ L')
    (𝓑 : SheafModuleStructure ℚ
      (((Stacks.Topology.pushforwardSheafFunctor actualBaseProjHom).rightDerived 1).obj
        ((Stacks.Topology.pushforwardSheafFunctor
          ConnectedPuncturedActual.actualBranchFree.inclusion').obj L')))
    (hCor47 : ∀ u (hu : u ∈ SlitPatch ∩ (g34UnitGerm : Set Base)),
      wtr_WeilAlg ((Prym).fiber (retainedSmoothingSelector ⟨u, hu.1⟩)))
    (X : Over (Spec ↧ℂ))
    [xGroup : GrpObj X] [xComm : IsCommMonObj X]
    [xIntegral : IsIntegral X.left] [xSmooth : Smooth X.hom]
    [xProjective : IsProjective X.hom] :
    G34TheoremAStatement X := by
  obtain ⟨_, _, _, _, _, R, slots, hrows⟩ :=
    hmwc_of_inputs n hn exists_finiteWeilModel exists_markedRoute
      continuous_weilClassifyingMap_at_markedRoute exists_paperHilbertSpaces
      exists_resolvedHilbertWords flatHilbertSlotFamily wordClass_transportFrame
  exact hmwc_feeds_w4_at_matches_target exists_isRelativeHilbertFamily_of_ample R
    (resolvedCycleClass R slots) hrows V hV 𝓐 L' eL 𝓑 hCor47 X

#print axioms hmwc_feeds_w4

end HodgeLean.Foundations.Program.G34Native.G34PaperHmwc
