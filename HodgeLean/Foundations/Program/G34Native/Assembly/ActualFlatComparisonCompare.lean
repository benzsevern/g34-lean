module

public import HodgeLean.Foundations.Program.G34Native.Assembly.ActualFlatComparison
import HodgeLean.Foundations.Program.G34Native.MarkedRootPeriodsFullDefs
import HodgeLean.Foundations.Program.RelativeTorusVHS

/-! # The flat comparison agrees with the slit comparison on the positive slit

For an integral datum read from the Prym assembly, `flatComparison` (from
`Assembly.ActualFlatComparison`, the identity, read through the defining equality of `D`:
`D.variation = b2b_vhs periods ..` is a conjunct of the existential
`marked_relative_prym_integral_data` that `D` is chosen from) agrees with `D.compare` on the
positive slit: `D.compare b hb`
is the assembly's comparison `(integralAssembly ..).choose b hb` (whose period evaluation
against `MarkedFullBasePrymTransport.slitPrymMark` is the identity) after `flatComparison b`
(`flatComparison_compare`, a heterogeneous equality because the two selected fibres are
indexed by the datum's radius and by `markedRootPlumbingRadius`). It is the only flat
comparison doing so at one positive parameter (`flat_comparison_unique`), and it makes
`D.compare` carry the transport of `D.variation.L` along every path of the punctured polydisc,
including paths around the punctures, to the transport of the Prym period VHS
(`compare_transport_of_assembly`). These are bookkeeping for that defining equality, not a
comparison of `D.variation` with an independently built local system; no Top premise is
supplied by them.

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

local notation "PrintedPrym" => markedPrintedGeometricPrymFamily.toPrymFamily

variable
    (hcover : IsCoveringMap MarkedFullBaseGlobalSheet.projection)
    (hmono : PrintedFibreMonodromyAgreement)
    (walks : HasWalks (compactDeck (printedCommonWindowFamily hcover hmono)))

variable
    (h : b2_IsPolarizedTorusFamily (Fin 17 → ℂ) (B := boundary_punctured 17)
      (periods hcover hmono walks) (filtration hcover hmono walks) (form hcover hmono walks))

set_option maxHeartbeats 400000 in
/-- On the positive slit, the slit comparison is the assembly's comparison after
`flatComparison`, for an integral datum read from the Prym assembly.
Source: internal: `marked_relative_prym_integral_data` (the datum's comparison is the assembly's
comparison, a conjunct of its existential) and `dualComparison_rfl_apply`. -/
theorem flatComparison_compare
    (data : MarkedDiagonalIntegralData MarkedPrintedUnitSlit.chart select)
    (hr : data.radius = markedRootPlumbingRadius)
    (hv : data.variation = (b2b_vhs (Fin 17 → ℂ) (periods hcover hmono walks)
      (filtration hcover hmono walks) (form hcover hmono walks) h))
    (hc : HEq data.compare (integralAssembly hcover hmono walks h).choose)
    (b : boundary_punctured 17) (hb : ∀ j, 0 < (b.val j).re) (x : data.variation.L.fiber b) :
    HEq (data.compare b hb x)
      ((integralAssembly hcover hmono walks h).choose b hb
        (flatComparison hcover hmono walks h data hv b x)) := by
  obtain ⟨radius, radius_pos, chart_mem, variation, weight_one, effective, lattice, lattice_fg,
    lattice_span, lattice_flat, compare, compare_filtration, compare_polarization,
    compare_integral, reference, reference_pos⟩ := data
  dsimp only [MarkedDiagonalIntegralData.radius] at hr
  subst hr
  dsimp only [MarkedDiagonalIntegralData.variation] at hv
  subst hv
  obtain rfl := eq_of_heq hc
  exact heq_of_eq (congrArg ((integralAssembly hcover hmono walks h).choose b hb)
    (dualComparison_rfl_apply hcover hmono walks h b x).symm)

set_option maxHeartbeats 400000 in
/-- Two flat comparisons that agree with the slit comparison at one positive parameter agree
on every fibre of the punctured polydisc.
Source: `boundary_punctured_pathConnectedSpace` and the injectivity of the assembly's
comparison (a linear equivalence). -/
theorem flat_comparison_unique
    (data : MarkedDiagonalIntegralData MarkedPrintedUnitSlit.chart select)
    (E E' : ∀ b, data.variation.L.fiber b ≃ₗ[ℚ] (b2b_vhs (Fin 17 → ℂ) (periods hcover hmono walks)
      (filtration hcover hmono walks) (form hcover hmono walks) h).L.fiber b)
    (hE : ∀ {b d : boundary_punctured 17} (p : Path.Homotopic.Quotient b d) x,
      E d (data.variation.L.transport p x) = (b2b_vhs (Fin 17 → ℂ) (periods hcover hmono walks)
      (filtration hcover hmono walks) (form hcover hmono walks) h).L.transport p (E b x))
    (hE' : ∀ {b d : boundary_punctured 17} (p : Path.Homotopic.Quotient b d) x,
      E' d (data.variation.L.transport p x) = (b2b_vhs (Fin 17 → ℂ) (periods hcover hmono walks)
      (filtration hcover hmono walks) (form hcover hmono walks) h).L.transport p (E' b x))
    (b₀ : boundary_punctured 17) (hb₀ : ∀ j, 0 < (b₀.val j).re)
    (hagree : ∀ x, HEq (data.compare b₀ hb₀ x)
      ((integralAssembly hcover hmono walks h).choose b₀ hb₀ (E b₀ x)))
    (hagree' : ∀ x, HEq (data.compare b₀ hb₀ x)
      ((integralAssembly hcover hmono walks h).choose b₀ hb₀ (E' b₀ x))) :
    E = E' := by
  have hbase : E b₀ = E' b₀ := by
    apply LinearEquiv.ext
    intro x
    exact ((integralAssembly hcover hmono walks h).choose b₀ hb₀).injective
      (eq_of_heq ((hagree x).symm.trans (hagree' x)))
  funext d
  have := boundary_punctured_pathConnectedSpace 17
  let p : Path.Homotopic.Quotient b₀ d :=
    Path.Homotopic.Quotient.mk (PathConnectedSpace.somePath b₀ d)
  apply LinearEquiv.ext
  intro y
  obtain ⟨x, rfl⟩ := (data.variation.L.transport p).surjective y
  rw [hE p x, hE' p x, hbase]

set_option maxHeartbeats 400000 in
/-- The slit comparison carries the transport of the slit local system along every path of
the punctured polydisc, including paths around the punctures, to the transport of the Prym
period VHS (the contragredient of the Prym period transport, `b2b_dualTransport_apply`) read
through the assembly's comparison.
Source: `flatComparison_compare` and `flatComparison_transport`. -/
theorem compare_transport_of_assembly
    (data : MarkedDiagonalIntegralData MarkedPrintedUnitSlit.chart select)
    (hr : data.radius = markedRootPlumbingRadius)
    (hv : data.variation = (b2b_vhs (Fin 17 → ℂ) (periods hcover hmono walks)
      (filtration hcover hmono walks) (form hcover hmono walks) h))
    (hc : HEq data.compare (integralAssembly hcover hmono walks h).choose)
    (b d : boundary_punctured 17) (hd : ∀ j, 0 < (d.val j).re)
    (p : Path.Homotopic.Quotient b d) (x : data.variation.L.fiber b) :
    HEq (data.compare d hd (data.variation.L.transport p x))
      ((integralAssembly hcover hmono walks h).choose d hd
        ((b2b_vhs (Fin 17 → ℂ) (periods hcover hmono walks)
      (filtration hcover hmono walks) (form hcover hmono walks) h).L.transport p (flatComparison hcover hmono walks h data hv b x))) :=
  (flatComparison_compare hcover hmono walks h data hr hv hc d hd _).trans
    (heq_of_eq (congrArg ((integralAssembly hcover hmono walks h).choose d hd)
      (flatComparison_transport hcover hmono walks h data hv p x)))

#print axioms flatComparison_compare
#print axioms flat_comparison_unique
#print axioms compare_transport_of_assembly

end HodgeLean.Foundations.Program.G34Native.G34ActualFlatComparison
