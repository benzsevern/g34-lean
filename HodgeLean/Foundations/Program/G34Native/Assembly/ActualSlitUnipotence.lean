module

public import HodgeLean.Foundations.Program.G34Native.Assembly.ActualHperiod
public import HodgeLean.Foundations.Program.G34Native.Assembly.ActualHdual
public import HodgeLean.Foundations.Program.G34Native.Assembly.R1SignTestChecks
public import HodgeLean.Foundations.Program.G34Native.MarkedPlumbingUnipotence

/-! # Degeneration unit U1: unipotent local monodromy at the actual slit datum

Unit U1: every coordinate monodromy of the actual slit variation
`(rootData slitComparison.data).variation` around the reference point is unipotent, in the exact
form of the `hT` binder of `schmid_polydisc_extension_aux`.

Route: the reference-mark transport law `x ↦ x + (−6) • N_j x` in the Appendix A marking
(`R1SignTestChecks.chained_transport_eq_top_convention` at `G34ActualAppendixPin.appendixCells`,
fed with D3 `g34_phi_actual_hdual` and P6 `g34_phi_actual_hperiod`) is the `htransport` input of
`marked_plumbing_monodromy_sq_zero_of_rational_comparison` at `D := rootData slitComparison.data`;
square zero then gives nilpotence.

D3 holds by construction of the chosen datum (`ActualHdual.lean`); the transport content is P6.
Assembly instrument: supplies one premise of Schmid's extension clause at the actual datum; it is
not evidence for the others. -/

@[expose] public section

noncomputable section

open HodgeLean.Foundations.Program HodgeLean.Papers HodgeLean.RealDefs HodgeLean.Adapters

namespace HodgeLean.Foundations.Program.G34Native

local notation "SlitD" => MarkedPhiPoweredTransportSplit.rootData G34ActualPins.slitComparison.data

set_option maxRecDepth 4096 in
set_option maxHeartbeats 400000 in
/-- U1, square-zero form: at the actual slit datum every coordinate monodromy `T_j` around the
reference point satisfies `(T_j − 1)² = 0`.
Source: G34 v1.5, §8.1, Lemma 8.2 (local monodromy unipotent with logarithm `ε c_j N_j` after the
base change `w_j^{|Z(G)| k_j m_j} = q_j`) and Appendix A, condition (H1) (checked against source),
through `marked_plumbing_monodromy_sq_zero_of_rational_comparison`,
`R1SignTestChecks.chained_transport_eq_top_convention`, `g34_phi_actual_hdual` and
`g34_phi_actual_hperiod`. -/
theorem g34_actual_slit_monodromy_sq_zero :
    ∀ j : Fin 17,
      ((boundary_monodromy (SlitD).variation (fun _ ↦ (SlitD).reference) j).toLinearMap - 1) ^ 2
        = 0 :=
  marked_plumbing_monodromy_sq_zero_of_rational_comparison SlitD
    G34ActualAppendixPin.appendixCells.marking (fun _ ↦ -(markedRootPlumbingCenterOrder : ℤ))
    (R1SignTestChecks.chained_transport_eq_top_convention G34ActualAppendixPin.appendixCells
      g34_phi_actual_hdual g34_phi_actual_hperiod)

/-- U1: at the actual slit datum every coordinate monodromy around
the reference point is unipotent, typed as the `hT` binder of `schmid_polydisc_extension_aux` at
`V := (rootData slitComparison.data).variation`, `z₀ := fun _ ↦ (rootData ..).reference`.
Source: G34 v1.5, §8.1, Lemma 8.2 and Appendix A (checked against source), through
`g34_actual_slit_monodromy_sq_zero`. -/
theorem g34_actual_slit_monodromy_isNilpotent :
    ∀ j : Fin 17,
      IsNilpotent ((boundary_monodromy (SlitD).variation (fun _ ↦ (SlitD).reference) j).toLinearMap
        - 1) :=
  fun j ↦ ⟨2, g34_actual_slit_monodromy_sq_zero j⟩

#print axioms g34_actual_slit_monodromy_sq_zero
#print axioms g34_actual_slit_monodromy_isNilpotent

end HodgeLean.Foundations.Program.G34Native
