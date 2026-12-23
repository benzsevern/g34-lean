module

public import HodgeLean.Papers.G34.Assembly.TopOfOpenGmW4
public import HodgeLean.Foundations.Program.G34Native.Assembly.G34PaperHmwcDefs
public import HodgeLean.Foundations.Program.G34Native.Assembly.G34PaperHmwcIncidence

/-! # The paper-family Hilbert word package at W4

Checks for the W4 application at the resolved Hilbert datum, using the
projective fibre test-family statement as an input.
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

attribute [local instance] gmFlatIso_card_ne_zero

local notation "B" => wtr_Domain 4
local notation "origin" => (Subtype.mk 0 (wtr_zero_mem 4) : B)
local notation "F" => boundary_g34_universalFamily
local notation "E" => (Fin (4 ^ 2) → ℂ)
local notation "Base" => (Fin 17 → ℂ)
local notation "Prym" => markedPrintedGeometricPrymFamily.toPrymFamily
local notation "SlitPatch" => (marked_smoothing_domain retainedSmoothingW : Set Base)
local notation "CSpec" => Spec (CommRingCat.of ℂ)

namespace G34PaperHmwcW4Checks

/-- W4's remaining input and conclusion types after fixing the Hilbert word atlas and labels.
Source: G34 v1.5, §6, Lemma 6.1 `lem:locus` and Theorem A (checked against source);
`G34GmPin.g34_actual_theoremA_of_open''_gm_w4`. -/
@[expose] def W4At (cycleIndex : Type) (cycleSpace : cycleIndex → Type)
    (cycleProjection : ∀ i, cycleSpace i → B)
    (cycleClass : ∀ i, cycleSpace i → topBettiL.fiber origin) : Prop :=
  ∀ (V : Type) [AddCommGroup V] [Module (MonoidAlgebra ℚ PrintedReflectionGroup) V]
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
          ConnectedPuncturedActual.actualBranchFree.inclusion').obj L'))),
    (∀ (frame : ∀ m, HQ ((F).univ m).X (2 * f1_weilDegree ((F).univ m)) ≃ₗ[ℚ]
        topBettiL.fiber origin),
      (∀ (m : B) (path : Path.Homotopic.Quotient m origin),
        frame m = (topBettiMark m).trans (topBettiL.transport path)) →
      ∀ m v, v ∈ f1_fibreClasses (F).univ frame m →
        ∃ i, ∃ p : cycleSpace i, cycleProjection i p = m ∧ cycleClass i p = v) →
    (∀ u (hu : u ∈ SlitPatch ∩ (g34UnitGerm : Set Base)),
      wtr_WeilAlg ((Prym).fiber (retainedSmoothingSelector ⟨u, hu.1⟩))) →
    ∀ (X : Over (Spec ↧ℂ)) [GrpObj X] [IsCommMonObj X]
    [IsIntegral X.left] [Smooth X.hom] [IsProjective X.hom],
    G34TheoremAStatement X

end G34PaperHmwcW4Checks

-- The W4 call is checked at its native binder types before specializing the atlas.
set_option maxRecDepth 4096 in
set_option maxHeartbeats 400000 in
private theorem w4At_of_cycle_arguments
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
    : G34PaperHmwcW4Checks.W4At cycleIndex cycleSpace cycleProjection cycleClass := by
  intro V vAdd vModule vFinite hV 𝓐 L' eL 𝓑 hRelative hCor47 X xGroup xComm xInt xSmooth xProj
  exact @G34GmPin.g34_actual_theoremA_of_open''_gm_w4
    V vAdd vModule vFinite hV 𝓐 L' eL 𝓑
    cycleIndex cycleCountable cycleDim cycleSpace cycleTopology cycleT2 cycleCharts cycleManifold
    cycleProjection cycleClass wordLength cycleIdeal hCycleProper hCycleHolomorphic
    hCycleLocallyConstant hCycleClass hRelative hCor47 X xGroup xComm xInt xSmooth xProj

section AtResolvedWords

variable {M : Over CSpec} {A : RelativeAbelianScheme M.left} {q : B → ComplexPoint M}
  {fibreIso : ∀ m, (b1_complexFiber A (q m)).total ≅ ((F).univ m).X}
  {H : HilbertModel M A q fibreIso}

private theorem w4At_of_rows (R : ResolvedWords H) (cls : ∀ i, R.space i → topBettiL.fiber origin)
    (hrows : SuppliesRows R cls) :
    G34PaperHmwcW4Checks.W4At R.index R.space R.projection cls :=
  @w4At_of_cycle_arguments R.index R.countable R.dim R.space R.topology R.t2 R.charts R.manifold
    R.projection cls R.length R.ideal R.proper R.holomorphic hrows.1 hrows.2

example (R : ResolvedWords H) (cls : ∀ i, R.space i → topBettiL.fiber origin)
    (hrows : SuppliesRows R cls) : G34PaperHmwcW4Checks.W4At R.index R.space R.projection cls :=
  w4At_of_rows R cls hrows

set_option maxHeartbeats 400000 in
private theorem incidenceForCompatibleFrame (testFamilies : IntegralFibreHilbertFamilies)
    (R : ResolvedWords H) (cls : ∀ i, R.space i → topBettiL.fiber origin)
    (hrows : SuppliesRows R cls) (frame : TransportFrame)
    (hframe : ∀ m (path : Path.Homotopic.Quotient m origin),
      frame m = (topBettiMark m).trans (topBettiL.transport path)) :
    ∀ m v, v ∈ f1_fibreClasses (F).univ frame m →
      ∃ i, ∃ p : R.space i, R.projection i p = m ∧ cls i p = v := by
  let D := G34PaperHmwcIncidence.ofResolvedWords R cls
  have hf : frame = transportFrame := funext fun m ↦
    (hframe m (D.originPath m)).trans (transportFrame_eq m (D.originPath m)).symm
  subst frame
  exact g34_same_family_incidence_target D
    ⟨G34PaperHmwcIncidence.label_eq_of_rows R cls hrows,
      G34PaperHmwcIncidence.represents_of_integralFibreHilbertFamilies testFamilies R cls,
      G34PaperHmwcIncidence.resolves_of_covers R cls⟩

set_option maxRecDepth 4096 in
set_option maxHeartbeats 400000 in
/-- This application supplies all three cycle premises of W4 at exactly the same resolved
Hilbert datum. The comparison uses the native W4 conclusion.
Source: G34 v1.5, §6, Lemma 6.1 and Theorem A (checked against source). -/
theorem hmwc_feeds_w4_at_matches_target (testFamilies : IntegralFibreHilbertFamilies)
    (R : ResolvedWords H) (cls : ∀ i, R.space i → topBettiL.fiber origin)
    (hrows : SuppliesRows R cls)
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
  let w4 := @G34GmPin.g34_actual_theoremA_of_open''_gm_w4 V ‹AddCommGroup V›
    ‹Module (MonoidAlgebra ℚ PrintedReflectionGroup) V›
    ‹Module.Finite (MonoidAlgebra ℚ PrintedReflectionGroup) V› hV 𝓐 L' eL 𝓑
  exact @w4 R.index R.countable R.dim R.space R.topology R.t2 R.charts R.manifold
    R.projection cls R.length R.ideal R.proper R.holomorphic hrows.1
    (fun frame hframe i p ↦ hrows.2 frame hframe i p)
    (fun frame hframe m v hv ↦
      incidenceForCompatibleFrame testFamilies R cls hrows frame hframe m v hv)
    hCor47 X xGroup xComm xIntegral xSmooth xProjective

end AtResolvedWords

#print axioms hmwc_feeds_w4_at_matches_target

end HodgeLean.Foundations.Program.G34Native.G34PaperHmwc
