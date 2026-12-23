module

public import HodgeLean.Papers.G34.Assembly.GmPin
public import HodgeLean.Papers.G34.Assembly.TopOfOpenAt

@[expose] public section

/-!
# PHI-1 wiring unit W3: the sibling final at the chain C slit pin

PAPER: weil-qsqrt3-v1.5.tex Theorem A (l.77–79), through §8.1 Lemma 8.1 `lem:gm` (l.467–473).

`G34GmPin.g34_actual_theoremA_of_open''_gm` takes the inputs of unit C19 (`V`, `hV`, `𝓐`, `hF`,
`L'`, `eL`, `𝓑`, `hG`, the binders of `LemGm.gmFlatIso`), then the binders of the final
`G34TopOfOpenUnread.g34_actual_theoremA_of_open''`
(`Foundations/Program/G34Native/Assembly/TopOfOpenUnread.lean:125–160`) byte for byte, with the
conclusion `G34TheoremAStatement X`. The body is unit W2's parametric final
`G34TopOfOpenAt.g34_actual_theoremA_of_open''_at` at chain C's `gmFlatIso`: its period map on the
germ is read at the chain C slit pin `pinTransfer prymSlitPin gmFlatIso` (`slitComparisonPinGm`),
whose `hdual` conjunct is `G34GmPin.g34_actual_hdual_gm`. No `…Leray` declaration at the Leray pin
is read, and `G34PlaneWitnessActual.actual_hdual` is not read.

The conclusion does not mention the pin: as a statement this final is no stronger than the Leray
sibling final. What it records is the route: its closure reads `gmFlatIso` (units C8, C8b, C11,
C17). Route A's final and its module are not changed. Assembly instrument: assumes the listed
premises; it is not evidence that they hold.
-/

noncomputable section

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

namespace HodgeLean.Papers.G34

local notation "B" => wtr_Domain 4
local notation "F" => boundary_g34_universalFamily
local notation "origin" => (Subtype.mk 0 (wtr_zero_mem 4) : B)
local notation "E" => (Fin (4 ^ 2) → ℂ)

local notation "Base" => (Fin 17 → ℂ)
local notation "Prym" => markedPrintedGeometricPrymFamily.toPrymFamily
local notation "SlitPatch" => (marked_smoothing_domain retainedSmoothingW : Set Base)

namespace G34GmPin

open LemGm

attribute [local instance] gmFlatIso_card_ne_zero

set_option maxRecDepth 4096 in
set_option maxHeartbeats 400000 in
/-- **Theorem A from the read rows at the chain C slit pin**. At the inputs of unit C19, the statement
of `G34TopOfOpenUnread.g34_actual_theoremA_of_open''` byte for byte (the 18 hypotheses and Top's
parameters `X` and its instances; conclusion the constant `G34TheoremAStatement X`). The body is unit
W2's `G34TopOfOpenAt.g34_actual_theoremA_of_open''_at` at chain C's `LemGm.gmFlatIso`, so the unpacked
`hdual` is `g34_actual_hdual_gm` and the period map on the germ is read at `slitComparisonPinGm`.
Source: G34 v1.5 (`weil-qsqrt3-v1.5.tex`), Theorem A (TeX l.77–79), argued in §9 "The group G34 and
the proof of Theorem A" (`sec:g34`, TeX l.527–556), through §8.2 Proposition 8.5 (`prop:boundary`, TeX
l.512–521) and §8.1 Lemma 8.1 `lem:gm` (i) and its proof (TeX l.467–473; checked against source);
`G34TopOfOpenUnread.g34_actual_theoremA_of_open''` (statement),
`G34TopOfOpenAt.g34_actual_theoremA_of_open''_at` (body), `LemGm.gmFlatIso`. Assembly instrument:
assumes the listed premises; it is not evidence that they hold. -/
theorem g34_actual_theoremA_of_open''_gm
    (V : Type) [AddCommGroup V] [Module (MonoidAlgebra ℚ PrintedReflectionGroup) V]
    [Module.Finite (MonoidAlgebra ℚ PrintedReflectionGroup) V] (hV : RationalSigmaModule V)
    (𝓐 : SheafModuleStructure ℚ
      ((isotypicHomSheaf (MonoidAlgebra ℚ PrintedReflectionGroup) V
        (TopCat.of (boundary_punctured 17))).obj
        (((TopCat.Sheaf.pushforward (ModuleCat.{0} (MonoidAlgebra ℚ PrintedReflectionGroup))
          actualBaseProjHom).rightDerived 1).obj (actualDeckStructure ℚ).sheaf)))
    (hF : d1_LocalSystem.IsLocallyConstantSheaf 𝓐.sheaf)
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
    (hG : d1_LocalSystem.IsLocallyConstantSheaf 𝓑.sheaf)
    (cycleIndex : Type) [cycleCountable : Countable cycleIndex]
    (cycleDim : cycleIndex → ℕ) (cycleSpace : cycleIndex → Type)
    [cycleTopology : ∀ i, TopologicalSpace (cycleSpace i)]
    [cycleT2 : ∀ i, T2Space (cycleSpace i)]
    [cycleCharts : ∀ i, ChartedSpace (Fin (cycleDim i) → ℂ) (cycleSpace i)]
    [cycleManifold : ∀ i, IsManifold 𝓘(ℂ, Fin (cycleDim i) → ℂ) ω (cycleSpace i)]
    (cycleProjection : ∀ i, cycleSpace i → B)
    (cycleClass : ∀ i, cycleSpace i → topBettiL.fiber origin)
    (wordLength : cycleIndex → ℕ)
    (cycleIdeal : ∀ i (p : cycleSpace i), Fin (wordLength i) →
      ((F).univ (cycleProjection i p)).X.left.IdealSheafData)
    (hCycleProper : ∀ i, IsProperMap (cycleProjection i))
    (hCycleHolomorphic : ∀ i,
      ContMDiff 𝓘(ℂ, Fin (cycleDim i) → ℂ) 𝓘(ℂ, E) ω (cycleProjection i))
    (hCycleLocallyConstant : ∀ i, IsLocallyConstant (cycleClass i))
    (hCycleClass : ∀ (frame : ∀ m, HQ ((F).univ m).X (2 * f1_weilDegree ((F).univ m)) ≃ₗ[ℚ]
        topBettiL.fiber origin),
      (∀ m (path : Path.Homotopic.Quotient m origin),
        frame m = (topBettiMark m).trans (topBettiL.transport path)) →
      ∀ i p, cycleClass i p = frame (cycleProjection i p)
        (∑ j : Fin (wordLength i),
          let A := (F).univ (cycleProjection i p)
          Top.restrictedHilbertClass A.X (f1_weilDegree A) (cycleIdeal i p j)))
    (hRelative : ∀ (frame : ∀ m, HQ ((F).univ m).X (2 * f1_weilDegree ((F).univ m)) ≃ₗ[ℚ]
        topBettiL.fiber origin),
      (∀ m (path : Path.Homotopic.Quotient m origin),
        frame m = (topBettiMark m).trans (topBettiL.transport path)) →
      ∀ m v, v ∈ f1_fibreClasses (F).univ frame m →
        ∃ i, ∃ p : cycleSpace i, cycleProjection i p = m ∧ cycleClass i p = v)
    (hCor47 : ∀ u (hu : u ∈ SlitPatch ∩ (g34UnitGerm : Set Base)),
      wtr_WeilAlg ((Prym).fiber (retainedSmoothingSelector ⟨u, hu.1⟩)))
    (X : Over (Spec ↧ℂ))
    [xGroup : GrpObj X] [xComm : IsCommMonObj X]
    [xIntegral : IsIntegral X.left] [xSmooth : Smooth X.hom]
    [xProjective : IsProjective X.hom] :
    G34TheoremAStatement X := by
  exact G34TopOfOpenAt.g34_actual_theoremA_of_open''_at (gmFlatIso V hV 𝓐 hF L' eL 𝓑 hG) cycleIndex cycleDim
    cycleSpace cycleProjection cycleClass wordLength cycleIdeal hCycleProper hCycleHolomorphic
    hCycleLocallyConstant hCycleClass hRelative hCor47 X

end G34GmPin

end HodgeLean.Papers.G34

#print axioms HodgeLean.Papers.G34.G34GmPin.g34_actual_theoremA_of_open''_gm
