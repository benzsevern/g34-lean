module

public import HodgeLean.Foundations.Program.G34Native.Assembly.ActualPins
import HodgeLean.Foundations.Program.G34Native.MarkedFullBasePlaneStabilityProofs
import HodgeLean.Foundations.Program.G34Native.MarkedRootPeriodsFullDefs
import HodgeLean.Foundations.Program.RelativeTorusVHS

/-! # The identity comparison of the slit local system with the Prym period VHS

The slit datum's comparison `D.compare b hb` is stated only for parameters `b` with positive
real parts. For an integral datum whose variation equals the Prym period VHS `b2b_vhs` of
`MarkedFullBasePrymTransport.periods`, this file reads the identity of that VHS on the fibres
of `D.variation.L`, through that equality, on every fibre of the punctured polydisc. At the
chosen pin the equality holds by the definition of `D` (a conjunct of the existential
`marked_relative_prym_integral_data` that `D` is chosen from), so this is not a comparison
with an independently built local system, and its flatness and monodromy statements carry no
content beyond that definition.

* `flatComparison`, `flatComparison_transport`: for any integral datum whose variation is the
  Prym period VHS `b2b_vhs` of `periods` (its local system is `b2b_dualLocalSystem periods` by
  definition), built without choice; flat along every path, including loops around the
  punctures.
* Agreement with `D.compare` on the positive slit, uniqueness and the transport law of
  `D.compare` are in `Assembly.ActualFlatComparisonCompare`.
* The instance at the chosen slit pin `G34ActualPins.slitComparison` is
  `Assembly.ActualFlatComparisonPin`.
* `slitPatch_scaled_re_pos`: every point of the retained window `SlitPatch` lies in the
  positive slit by the definition of `marked_smoothing_domain`, so the
  positivity binder `hb` of the Top compatibility premises holds on all of `SlitPatch ∩ germ`.
  The extension across the slit is still carried by the Top premises `hψ` (`AnalyticAt ψ 0`)
  and `hψ_compat_graph`.

Assembly instrument: assumes the listed premises. -/

@[expose] public section

noncomputable section

open CategoryTheory
open HodgeLean.Foundations.Program HodgeLean.Papers HodgeLean.RealDefs HodgeLean.Adapters
open HodgeLean.Foundations.Library.Families.CompactChartContinuation

namespace HodgeLean.Foundations.Program.G34Native.G34ActualFlatComparison

open MarkedCompactTotal (PrintedFibreMonodromyAgreement printedCommonWindowFamily)
open MarkedPrintedUnitSlit (point select)
open MarkedFullBasePrymTransport (periods filtration form integralAssembly slitPrymMark)
open MarkedReferencePrymEndpoint (boundaryAnchor)

local notation "PrintedPrym" => markedPrintedGeometricPrymFamily.toPrymFamily

section Generic

variable
    (hcover : IsCoveringMap MarkedFullBaseGlobalSheet.projection)
    (hmono : PrintedFibreMonodromyAgreement)
    (walks : HasWalks (compactDeck (printedCommonWindowFamily hcover hmono)))

variable
    (h : b2_IsPolarizedTorusFamily (Fin 17 → ℂ) (B := boundary_punctured 17)
      (periods hcover hmono walks) (filtration hcover hmono walks) (form hcover hmono walks))

/-- The identity of the fibre of the Prym period VHS `b2b_vhs` (whose local system is the
dual of the Prym periods `MarkedFullBasePrymTransport.periods`), read on the fibre of a
variation equal to it.
Source: `b2b_vhs`. -/
def dualComparison (V : d1_PolarizedVHS (Fin 17 → ℂ) (boundary_punctured 17))
    (hv : V = (b2b_vhs (Fin 17 → ℂ) (periods hcover hmono walks)
      (filtration hcover hmono walks) (form hcover hmono walks) h))
    (b : boundary_punctured 17) :
    V.L.fiber b ≃ₗ[ℚ] (b2b_vhs (Fin 17 → ℂ) (periods hcover hmono walks)
      (filtration hcover hmono walks) (form hcover hmono walks) h).L.fiber b :=
  Eq.rec (motive := fun V' _ ↦ V'.L.fiber b ≃ₗ[ℚ] (b2b_vhs (Fin 17 → ℂ) (periods hcover hmono walks)
      (filtration hcover hmono walks) (form hcover hmono walks) h).L.fiber b)
    (LinearEquiv.refl ℚ ((b2b_vhs (Fin 17 → ℂ) (periods hcover hmono walks)
      (filtration hcover hmono walks) (form hcover hmono walks) h).L.fiber b)) hv.symm

/-- At the Prym period VHS itself, `dualComparison` is the identity.
Source: `dualComparison`. -/
theorem dualComparison_rfl_apply (b : boundary_punctured 17)
    (x : (b2b_vhs (Fin 17 → ℂ) (periods hcover hmono walks)
      (filtration hcover hmono walks) (form hcover hmono walks) h).L.fiber b) :
    dualComparison hcover hmono walks h (b2b_vhs (Fin 17 → ℂ) (periods hcover hmono walks)
      (filtration hcover hmono walks) (form hcover hmono walks) h) rfl b x = x :=
  LinearEquiv.refl_apply x

/-- `dualComparison` is flat: it carries the transport of `V` to the transport of the Prym
period VHS along every path of the punctured polydisc.
Source: `dualComparison_rfl_apply`. -/
theorem dualComparison_transport (V : d1_PolarizedVHS (Fin 17 → ℂ) (boundary_punctured 17))
    (hv : V = (b2b_vhs (Fin 17 → ℂ) (periods hcover hmono walks)
      (filtration hcover hmono walks) (form hcover hmono walks) h))
    {b d : boundary_punctured 17} (p : Path.Homotopic.Quotient b d) (x : V.L.fiber b) :
    dualComparison hcover hmono walks h V hv d (V.L.transport p x) =
      (b2b_vhs (Fin 17 → ℂ) (periods hcover hmono walks)
      (filtration hcover hmono walks) (form hcover hmono walks) h).L.transport p (dualComparison hcover hmono walks h V hv b x) := by
  subst hv
  exact (dualComparison_rfl_apply hcover hmono walks h d _).trans
    (congrArg ((b2b_vhs (Fin 17 → ℂ) (periods hcover hmono walks)
      (filtration hcover hmono walks) (form hcover hmono walks) h).L.transport p) (dualComparison_rfl_apply hcover hmono walks h b x)).symm

/-- `dualComparison` is the identity up to the equality of variations.
Source: `dualComparison`. -/
theorem dualComparison_heq (V : d1_PolarizedVHS (Fin 17 → ℂ) (boundary_punctured 17))
    (hv : V = (b2b_vhs (Fin 17 → ℂ) (periods hcover hmono walks)
      (filtration hcover hmono walks) (form hcover hmono walks) h))
    (b : boundary_punctured 17) :
    HEq (dualComparison hcover hmono walks h V hv b) (LinearEquiv.refl ℚ ((b2b_vhs (Fin 17 → ℂ) (periods hcover hmono walks)
      (filtration hcover hmono walks) (form hcover hmono walks) h).L.fiber b)) := by
  subst hv
  exact HEq.rfl

/-- The identity, read through the defining equality of `D`: for an integral datum whose
variation is the Prym period VHS (the dual of the Prym periods), the identity of that VHS on
every fibre of the punctured polydisc, read on the fibres of `data.variation.L`.
Source: `dualComparison`. -/
def flatComparison
    (data : MarkedDiagonalIntegralData MarkedPrintedUnitSlit.chart select)
    (hv : data.variation = (b2b_vhs (Fin 17 → ℂ) (periods hcover hmono walks)
      (filtration hcover hmono walks) (form hcover hmono walks) h))
    (b : boundary_punctured 17) :
    data.variation.L.fiber b ≃ₗ[ℚ] (b2b_vhs (Fin 17 → ℂ) (periods hcover hmono walks)
      (filtration hcover hmono walks) (form hcover hmono walks) h).L.fiber b :=
  dualComparison hcover hmono walks h data.variation hv b

/-- `flatComparison` is the identity up to the equality of variations.
Source: `dualComparison_heq`. -/
theorem flatComparison_heq
    (data : MarkedDiagonalIntegralData MarkedPrintedUnitSlit.chart select)
    (hv : data.variation = (b2b_vhs (Fin 17 → ℂ) (periods hcover hmono walks)
      (filtration hcover hmono walks) (form hcover hmono walks) h))
    (b : boundary_punctured 17) :
    HEq (flatComparison hcover hmono walks h data hv b) (LinearEquiv.refl ℚ ((b2b_vhs (Fin 17 → ℂ) (periods hcover hmono walks)
      (filtration hcover hmono walks) (form hcover hmono walks) h).L.fiber b)) :=
  dualComparison_heq hcover hmono walks h data.variation hv b

/-- `flatComparison` (the identity, read through the defining equality of `D`) is flat along
every path of the punctured polydisc: naturality of the identity.
Source: `dualComparison_transport`. -/
theorem flatComparison_transport
    (data : MarkedDiagonalIntegralData MarkedPrintedUnitSlit.chart select)
    (hv : data.variation = (b2b_vhs (Fin 17 → ℂ) (periods hcover hmono walks)
      (filtration hcover hmono walks) (form hcover hmono walks) h))
    {b d : boundary_punctured 17} (p : Path.Homotopic.Quotient b d)
    (x : data.variation.L.fiber b) :
    flatComparison hcover hmono walks h data hv d (data.variation.L.transport p x) =
      (b2b_vhs (Fin 17 → ℂ) (periods hcover hmono walks)
      (filtration hcover hmono walks) (form hcover hmono walks) h).L.transport p (flatComparison hcover hmono walks h data hv b x) :=
  dualComparison_transport hcover hmono walks h data.variation hv p x

end Generic

/-! ### The retained window lies in the positive slit -/

/-- Every point of the retained window `marked_smoothing_domain retainedSmoothingW`, scaled by a
positive radius, has coordinates with positive real parts. So the positivity binder `hb` of the
Top premises `hperiod_compat_marking` and `hperiod_compat_vhs` holds at every point of
`SlitPatch ∩ germ`. This unfolds the definition; the extension across the slit is carried by
`hψ` and `hψ_compat_graph`.
Source: `marked_smoothing_domain` (the meet with `boundary_positiveSlit`) and
`Complex.div_ofReal_re`. -/
theorem slitPatch_scaled_re_pos (r : ℝ) (hr : 0 < r) (u : Fin 17 → ℂ)
    (hu : u ∈ (marked_smoothing_domain retainedSmoothingW : Set (Fin 17 → ℂ))) (j : Fin 17) :
    0 < (u j / (r : ℂ)).re := by
  rw [Complex.div_ofReal_re]
  exact div_pos (hu.2 j) hr

/-- A parameter with a coordinate of nonpositive real part is not in the retained window.
Source: `marked_smoothing_domain` and `boundary_positiveSlit`. -/
theorem not_mem_slitPatch_of_re_nonpos (u : Fin 17 → ℂ) (j : Fin 17) (hj : (u j).re ≤ 0) :
    u ∉ (marked_smoothing_domain retainedSmoothingW : Set (Fin 17 → ℂ)) :=
  fun hu ↦ absurd (hu.2 j) (not_lt.mpr hj)

/-- Falsifier: the constant parameter `-1/2` is not in the retained window, so the
positive-slit containment is not vacuous.
Source: `not_mem_slitPatch_of_re_nonpos`. -/
theorem neg_half_not_mem_slitPatch :
    (fun _ ↦ (-1 / 2 : ℂ)) ∉ (marked_smoothing_domain retainedSmoothingW : Set (Fin 17 → ℂ)) :=
  not_mem_slitPatch_of_re_nonpos _ 0 (by norm_num)

#print axioms flatComparison
#print axioms flatComparison_transport
#print axioms slitPatch_scaled_re_pos
#print axioms neg_half_not_mem_slitPatch

end HodgeLean.Foundations.Program.G34Native.G34ActualFlatComparison
