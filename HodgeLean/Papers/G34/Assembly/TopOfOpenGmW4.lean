module

public import HodgeLean.Papers.G34.Assembly.TopOfOpenGm
public import HodgeLean.Foundations.Program.G34Native.LemGm.CompactParabolicLocalConstancy

@[expose] public section

/-!
# The final statement with the local constancy inputs supplied

PAPER: weil-qsqrt3-v1.5.tex Theorem A (l.77–79), through §8.1 Lemma 8.1 `lem:gm` (statement l.467,
proof l.472: the local systems `Hom_{K[G]}(V_σ, R¹a_*K)` and `R¹π̄_*(j_*L′)` on `B`). The binders `hF`,
`hG` are the local constancy inputs (`isotypicR1_isLocallyConstant`, `gmR1_isLocallyConstant`; shape
check `w3Binders_feed`).

`G34GmPin.g34_actual_theoremA_of_open''_gm_w4` has the binders of
`G34GmPin.g34_actual_theoremA_of_open''_gm` (`TopOfOpenGm.lean`) byte for byte, except that the two
local constancy hypotheses `hF` and `hG` are removed; nothing is added. Its body is that statement with
`hF := LemGm.isotypicR1_isLocallyConstant V hV 𝓐` and `hG := LemGm.gmR1_isLocallyConstant V hV L' eL 𝓑`
(unit G2b). Both G2b statements hold for every `ℚ`-form `𝓐`, `𝓑` and every `L′`, `eL`, so the final's
binders `𝓐`, `L'`, `eL`, `𝓑` are passed through unchanged. Assembly instrument: assumes the listed
premises; it is not evidence that they hold. -/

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
/-- **Theorem A from the read rows at the chain C slit pin, local constancy supplied** (unit W4).
The binders of W3's `g34_actual_theoremA_of_open''_gm` byte for byte without `hF` and `hG`:
C19's data `V`, `hV`, `𝓐`, `L'`, `eL`, `𝓑`, then the 18 hypotheses of the final
`G34TopOfOpenUnread.g34_actual_theoremA_of_open''` and Top's parameters `X` and its instances;
conclusion the constant `G34TheoremAStatement X`. The local constancy of `𝓐` and `𝓑` comes from
unit G2b: `LemGm.isotypicR1_isLocallyConstant` (W3's `hF`) and `LemGm.gmR1_isLocallyConstant`
(W3's `hG`, through C8's `gmSheafIsoDeck`).
Source: G34 v1.5 (`weil-qsqrt3-v1.5.tex`), Theorem A (TeX l.77–79), argued
in §9 (`sec:g34`, TeX l.527–556) through §8.1 Lemma 8.1 `lem:gm` (i), statement TeX l.467 and proof
TeX l.472 (checked against source); `G34GmPin.g34_actual_theoremA_of_open''_gm` (W3, body),
`LemGm.isotypicR1_isLocallyConstant`, `LemGm.gmR1_isLocallyConstant` (G2b).
Assembly instrument: assumes the listed premises; it is not evidence that they hold. -/
theorem g34_actual_theoremA_of_open''_gm_w4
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
  exact g34_actual_theoremA_of_open''_gm V hV 𝓐 (LemGm.isotypicR1_isLocallyConstant V hV 𝓐) L' eL 𝓑
    (LemGm.gmR1_isLocallyConstant V hV L' eL 𝓑) cycleIndex cycleDim cycleSpace cycleProjection cycleClass
    wordLength cycleIdeal hCycleProper hCycleHolomorphic hCycleLocallyConstant hCycleClass hRelative hCor47 X

end G34GmPin

end HodgeLean.Papers.G34

#print axioms HodgeLean.Papers.G34.G34GmPin.g34_actual_theoremA_of_open''_gm_w4
