module
-- shake: keep-all

public import HodgeLean.Foundations.Program.G34Native.MarkedRootPlumbing

@[expose] public section

noncomputable section

open HodgeLean.Foundations.Program

namespace HodgeLean.Foundations.Program.G34Native.MarkedPrintedUnitSlit

/-- Restrict the powered Appendix A chart to the base of the common variation.
Source: `markedRootPlumbingChart` and `boundary_punctured`. -/
def chart : TopologicalSpace.Opens (Fin 17 → ℂ) :=
  markedRootPlumbingChart markedRootPlumbingExponent ⊓ boundary_punctured 17

example : chart ≤ boundary_punctured 17 := inf_le_right

/-- Keep the printed selector on the restricted domain.
Source: `markedRootPlumbingSelector`. -/
def select (t : marked_smoothing_domain chart) : PrintedCoverIndex :=
  markedRootPlumbingSelector markedRootPlumbingExponent ⟨t.val, t.property.1.1, t.property.2⟩

example (t : marked_smoothing_domain chart) :
    select t =
      markedRootPlumbingSelector markedRootPlumbingExponent ⟨t.val, t.property.1.1, t.property.2⟩ :=
  rfl

/-- The radius-one embedding into the restricted positive slit.
Source: `marked_root_plumbing_radius_mem` and `markedRootPlumbingRadius`. -/
def point (b : boundary_punctured 17) (hb : ∀ j, 0 < (b.val j).re) :
    marked_smoothing_domain chart :=
  ⟨fun j ↦ (markedRootPlumbingRadius : ℂ) * b.val j, by
    have h := marked_root_plumbing_radius_mem markedRootPlumbingExponent b hb
    refine ⟨⟨h.1, ?_⟩, h.2⟩
    change (fun j ↦ (markedRootPlumbingRadius : ℂ) * b.val j) ∈ boundary_punctured 17
    have hpoint : (fun j ↦ (markedRootPlumbingRadius : ℂ) * b.val j) = b.val := by
      funext j
      rw [markedRootPlumbingRadius, Complex.ofReal_one, one_mul]
    exact hpoint.symm ▸ b.property⟩

example (b : boundary_punctured 17) (hb : ∀ j, 0 < (b.val j).re) (j : Fin 17) :
    (point b hb).val j = (markedRootPlumbingRadius : ℂ) * b.val j := rfl

end HodgeLean.Foundations.Program.G34Native.MarkedPrintedUnitSlit
