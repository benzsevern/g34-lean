module

public import HodgeLean.Foundations.Program.G34Native.MarkedFullBaseGlobalSheetDefs
public import HodgeLean.Foundations.Program.G34Native.MarkedFullBaseTransportedSlitsChecks
import all HodgeLean.Foundations.Program.G34Native.MarkedFullBaseTransportedSlitsChecks
public import Mathlib.Topology.Homotopy.Basic

@[expose] public section

noncomputable section

open Set Topology HodgeLean.Foundations.Program

namespace HodgeLean.Foundations.Program.G34Native.MarkedFullBaseE2Marking

open MarkedFullBaseGlobalSheet (centreCover centreIndex centreInfinity referenceParameter)
open MarkedFullBaseTransportedSlitsChecks (poweredAppendixClasses)

local notation "Dref" => centreCover referenceParameter
local notation "yref" => centreInfinity referenceParameter

/-- Compare the exporter chart and the horizontal sphere chart in the powered complement.
Source: `markedPlumbingBaseChart`, `markedPlumbingSlitPath` and Appendix A. -/
def ReferenceExportChartHomotopy : Prop :=
    let t := (⟨fun j ↦ (markedRootPlumbingRadius : ℂ) * referenceParameter.val j,
      marked_root_plumbing_radius_mem markedRootPlumbingExponent referenceParameter
        marked_root_plumbing_reference_pos⟩ :
        ↥(marked_smoothing_domain (smoothing_power_neighborhood marked_plumbing_neighborhood
          markedRootPlumbingExponent)))
    let T := markedPlumbingBaseChart markedRootPlumbingExponent
    ∃ f g : C(↥(Set.range (markedPlumbingBaseBranches markedRootPlumbingExponent
          (markedPlumbingBaseReference markedRootPlumbingExponent)))ᶜ, (Dref).puncturedBase),
      (∀ z, (f z : OnePoint ℂ) = (T.move t z : OnePoint ℂ)) ∧
      (∀ z, (g z : OnePoint ℂ) =
        MarkedFullBaseTransportedSlits.poweredReferenceSphereChart z.val) ∧
      Nonempty (f.Homotopy g)

example (h : ReferenceExportChartHomotopy) : ReferenceExportChartHomotopy := h

end HodgeLean.Foundations.Program.G34Native.MarkedFullBaseE2Marking
