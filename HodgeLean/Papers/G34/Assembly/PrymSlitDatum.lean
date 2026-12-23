module

public import HodgeLean.Papers.G34.Assembly.PrymSlitDatumProofs
public import HodgeLean.Foundations.Program.TorusCohomologyDescent

@[expose] public section

/-!
# The choice-free evaluation law and the integral dual lattice (Leray chain D, unit F′1)

The comparison `MarkedActualRationalComparison.actualPeriodDualComparison` is built from
`actualPeriodMark` without reading the existential `MarkedFullBasePrymTransport.integralAssembly`.
This unit states, for it, the two laws that the chosen comparison of `integralAssembly` was
used for, so that unit F′2 can build the slit datum on the Prym period VHS with no existential:

- `actualPeriodDualComparison_periodEval`: on every positive parameter `b`, the comparison of a
  rational character `x` evaluates on the Prym period `slitPrymMark l` as `x l` (the evaluation
  law of `integralAssembly`'s `choose_spec.1`, here for the choice-free comparison).
- `integralDualLattice` (definitions module): the characters with integer values on every period.
  Its lattice laws `integralDualLattice_fg`, `integralDualLattice_span`, `integralDualLattice_flat`
  come from `torus_integralCharacters_flat` at the empty family of comparison points.
- `actualPeriodDualComparison_integral`: a character lies in the integral dual lattice iff its
  comparison has integer periods on the selected Prym fibre.

Scope: claimed, these statements at the actual family. Not claimed: the slit datum, its pin or
the reference dual (unit F′2), the Leray pin (unit F′3), the sheaf clause of `lem:gm`.
Assembly instrument: assumes the listed premises; it is not evidence that they hold.
-/

noncomputable section

open HodgeLean.Foundations.Program HodgeLean.Papers HodgeLean.RealDefs HodgeLean.Adapters
open HodgeLean.Foundations.Program.G34Native
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj

namespace HodgeLean.Papers.G34.G34PrymSlitDatum

open MarkedPrintedUnitSlit (point select)

local notation "hcoverActual" => MarkedFullBaseGlobalSheet.global_projection_isCoveringMap
local notation "hmonoActual" => MarkedCompactTotal.printed_fibre_monodromy_agreement_actual
local notation "walksActual" => printedCommonWindow_hasWalks hcoverActual hmonoActual
local notation "ActualPeriods" =>
  MarkedFullBasePrymTransport.periods hcoverActual hmonoActual walksActual
local notation "Family" => markedPrintedGeometricPrymFamily.toPrymFamily

set_option maxHeartbeats 400000 in
/-- **Choice-free evaluation law.** On every positive parameter, the period comparison
`actualPeriodDualComparison` of a rational character `x` of the Prym periods evaluates on the
Prym period `slitPrymMark l` of the selected fibre as `x l`.
Source: G34 v1.5, §3.2 Lemma 3.3 and §8.1 Lemma 8.2 (checked against source): the rational
homology of the Prym fibre is the rational span of its period lattice, and the local
base-change identifies the fibre of the period local system with the selected Prym fibre; the
choice-free counterpart of `integralAssembly`'s evaluation law. -/
theorem actualPeriodDualComparison_periodEval (b : boundary_punctured 17)
    (hb : ∀ j, 0 < (b.val j).re)
    (x : b2b_dual ((ActualPeriods).fiber b)) (l : (ActualPeriods).fiber b) :
    b63g4_periodEval ((Family).fiber (select (point b hb))).X
        (MarkedFullBasePrymTransport.slitPrymMark hcoverActual hmonoActual walksActual b hb l)
        (MarkedActualRationalComparison.actualPeriodDualComparison b hb x) = x l :=
  actualPeriodDualComparison_periodEval_aux b hb x l

set_option maxHeartbeats 400000 in
/-- **Integrality.** A rational character lies in the integral dual lattice iff its comparison
takes integer values on every period of the selected Prym fibre.
Source: G34 v1.5, §3.2 Lemma 3.3 and §8.1 Lemma 8.2 (checked against source): the integral
structure on the rational cohomology of the Prym fibre is the dual of its period lattice;
`actualPeriodDualComparison_periodEval` and the bijectivity of `slitPrymMark`. -/
theorem actualPeriodDualComparison_integral (b : boundary_punctured 17)
    (hb : ∀ j, 0 < (b.val j).re) (x : b2b_dual ((ActualPeriods).fiber b)) :
    x ∈ integralDualLattice b ↔ ∀ l, ∃ m : ℤ,
      b63g4_periodEval ((Family).fiber (select (point b hb))).X l
        (MarkedActualRationalComparison.actualPeriodDualComparison b hb x) = (m : ℚ) :=
  actualPeriodDualComparison_integral_aux b hb x

set_option maxHeartbeats 400000 in
/-- The integral dual lattice is the integral-character lattice of `torus_integralCharacters_flat`
(at the empty family of comparison points), with its finiteness, span and flatness laws. Source:
Birkenhake–Lange, Complex Abelian Varieties, 2nd ed. (2004), §1.1 (citation not checked against the
text); `torus_integralCharacters_flat`, `mem_integralDualLattice`. -/
theorem integralDualLattice_laws :
    (∀ b, (integralDualLattice b).FG) ∧
      (∀ b, Submodule.span ℚ (integralDualLattice b :
        Set ((b2b_dualLocalSystem (ActualPeriods)).fiber b)) = ⊤) ∧
      (∀ b b' (path : Path.Homotopic.Quotient b b') x, x ∈ integralDualLattice b →
        (b2b_dualLocalSystem (ActualPeriods)).transport path x ∈ integralDualLattice b') := by
  let X : Empty → Over (Spec ↧ℂ) := fun p ↦ nomatch p
  let instGrp : ∀ p, GrpObj (X p) := fun p ↦ nomatch p
  let instIntegral : ∀ p, IsIntegral (X p).left := fun p ↦ nomatch p
  let instSmooth : ∀ p, Smooth (X p).hom := fun p ↦ nomatch p
  let instProjective : ∀ p, IsProjective (X p).hom := fun p ↦ nomatch p
  obtain ⟨_, Λ, _, hfg, hspan, hflat, hint, _⟩ :=
    torus_integralCharacters_flat (ActualPeriods) (C := Empty) (fun p ↦ nomatch p) X
      (fun p ↦ nomatch p)
  have hΛ (b : boundary_punctured 17) : Λ b = integralDualLattice b :=
    Submodule.ext fun x ↦ (hint b x).trans (mem_integralDualLattice b x).symm
  refine ⟨fun b ↦ ?_, fun b ↦ ?_, fun b b' path x hx ↦ ?_⟩
  · rw [← hΛ b]
    exact hfg b
  · rw [← hΛ b]
    exact hspan b
  · rw [← hΛ b']
    rw [← hΛ b] at hx
    exact hflat b b' path x hx

set_option maxHeartbeats 400000 in
/-- The integral dual lattice is finitely generated.
Source: `integralDualLattice_laws`. -/
theorem integralDualLattice_fg (b : boundary_punctured 17) : (integralDualLattice b).FG :=
  integralDualLattice_laws.1 b

set_option maxHeartbeats 400000 in
/-- The integral dual lattice spans the rational dual.
Source: `integralDualLattice_laws`. -/
theorem integralDualLattice_span (b : boundary_punctured 17) :
    Submodule.span ℚ (integralDualLattice b :
      Set ((b2b_dualLocalSystem (ActualPeriods)).fiber b)) = ⊤ :=
  integralDualLattice_laws.2.1 b

set_option maxHeartbeats 400000 in
/-- The integral dual lattice is flat for the transport of the dual local system.
Source: `integralDualLattice_laws`. -/
theorem integralDualLattice_flat (b b' : boundary_punctured 17)
    (path : Path.Homotopic.Quotient b b') (x : (b2b_dualLocalSystem (ActualPeriods)).fiber b)
    (hx : x ∈ integralDualLattice b) :
    (b2b_dualLocalSystem (ActualPeriods)).transport path x ∈ integralDualLattice b' :=
  integralDualLattice_laws.2.2 b b' path x hx

#print axioms actualPeriodDualComparison_periodEval
#print axioms actualPeriodDualComparison_integral
#print axioms integralDualLattice_laws
#print axioms integralDualLattice_fg
#print axioms integralDualLattice_span
#print axioms integralDualLattice_flat

end HodgeLean.Papers.G34.G34PrymSlitDatum
