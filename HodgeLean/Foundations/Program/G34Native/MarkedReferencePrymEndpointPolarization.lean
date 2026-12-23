module
-- shake: keep-all

public import HodgeLean.Foundations.Program.G34Native.MarkedReferencePrymEndpointPolarizationProofs
public import HodgeLean.Foundations.Program.G34Native.MarkedReferencePrymMotionPolarization

/-! # FM-5a: the compact endpoint lift preserves the polarization

Scope. Claimed: (1) `endpointLift_intersection`: the period marking of the compact endpoint lift
`endpointLift D h` carries the printed curve's intersection form to the selected curve's
(the lift is a homeomorphism of compact surfaces isotopic through the
family, hence of degree `+1`); (2) `comparison_polarization`: implication from (1) to
preservation of the factor polarization by `comparison D h`, through the
`MarkedReferencePrymMotion.transport_polarization_of_intersection`. Not claimed: anything about
other lifts, the sign or value of the `CellsReadsSlitForm` scale (FM-5b, FM-5c).
Unit FM-5a. -/

@[expose] public section

noncomputable section

open HodgeLean.Papers HodgeLean.RealDefs HodgeLean.Adapters

namespace HodgeLean.Foundations.Program.G34Native.MarkedReferencePrymEndpoint

local notation "e" => markedRootPlumbingExponent
local notation "Geo" => markedPrintedGeometricPrymFamily
local notation "F" => markedPrintedGeometricPrymFamily.toPrymFamily
local notation "C₀" => (GeometricPrymFamily.cover Geo printedCoverBase)
local notation "Data" => MarkedDiagonalIntegralData (markedRootPlumbingChart e) (markedRootPlumbingSelector e)
set_option quotPrecheck false in
local notation "E[" a "]" =>
  polarizationForm (torusCohomology_cupProductOf (g32t_Sixfold.X (g34h_PrymFamily.fiber F a)))
    (g34h_PrymFamily.nondegenerate F a)

set_option maxHeartbeats 400000 in
/-- The compact endpoint lift has degree `+1` on periods: its period marking carries the printed
curve's intersection form to the selected curve's. The lift covers the sphere motion
`MarkedReferencePrymMotion.move e (anchor D)`, which is isotopic to the identity through the
ambient slit motion, so the lift is orientation preserving.
Source: G34 v1.5 (weil-qsqrt3-v1.5.tex), §3.2, Definition 3.2 (restricted polarization of the
Prym–Tyurin factor) and §6, proof of Theorem 6.2 (over a simply connected polydisc the factor
homology with its Hermitian form is a flat bundle), checked against source; Farkas–Kra, Riemann
Surfaces, 2nd ed. (1992), §III.1 (intersection numbers are invariant under
orientation-preserving homeomorphisms), citation not checked against the text. -/
theorem endpointLift_intersection (D : Data) (h : MatchingMonodromy D)
    (x y : b3_periodLattice ℂ (C₀).C) :
    ((Geo).factor (index D)).intersection
        (retainedCoverPeriodMark (endpointLift D h).val x)
        (retainedCoverPeriodMark (endpointLift D h).val y) =
      ((Geo).factor printedCoverBase).intersection x y :=
  MarkedReferencePrymEndpointPolarizationProofs.endpointLift_intersection_aux D h x y

set_option maxHeartbeats 400000 in
/-- FM-5a: the endpoint comparison preserves the polarization forms.
Source: `endpointLift_intersection` and
`MarkedReferencePrymMotion.transport_polarization_of_intersection`; Birkenhake–Lange, Complex
Abelian Varieties, 2nd ed. (2004), §§4.1–4.2, 12.1 (citation not checked against the text). -/
theorem comparison_polarization (D : Data) (h : MatchingMonodromy D)
    (x y : HQ (g34h_PrymFamily.fiber F (index D)).X 1) :
    E[index D] x y = E[printedCoverBase] (comparison D h x) (comparison D h y) :=
  MarkedReferencePrymMotion.transport_polarization_of_intersection
    (endpointLift D h).val (endpointLift D h).property.2 (endpointLift_intersection D h) x y

example (D : Data) (h : MatchingMonodromy D) (x : HQ (g34h_PrymFamily.fiber F (index D)).X 1) :
    E[index D] x x = E[printedCoverBase] (comparison D h x) (comparison D h x) :=
  comparison_polarization D h x x

#print axioms comparison_polarization

end HodgeLean.Foundations.Program.G34Native.MarkedReferencePrymEndpoint
