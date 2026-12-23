module

public import HodgeLean.Foundations.Program.G34Native.Assembly.ActualPins

/-! # The unit germ and the rescaling premise at the chosen slit pin

`g34_actual_theoremA_of_premises` takes an open germ `germ` of the base at the origin
(`hgerm`) and the rescaling premise `hscale`: on the slit patch inside the germ, dividing by the
radius of the powered slit datum lands in the punctured unit polydisc. This file chooses the
open unit ball of the sup norm as the germ and checks `hscale` there at the chosen slit pin
`G34ActualPins.slitComparison`, whose radius is `markedRootPlumbingRadius = 1`.
Assembly instrument: supplies two binders of the assembly; it is not evidence for the others. -/

@[expose] public section

noncomputable section

open HodgeLean.Foundations.Program

namespace HodgeLean.Foundations.Program.G34Native

/-- The open unit ball of the sup norm on the boundary base, used as the period germ.
Source: G34 v1.5 (weil-qsqrt3-v1.5), §8.2, Proposition 8.5: the period map is taken on a
neighbourhood of the origin inside the unit polydisc (citation not checked against the text). -/
def g34UnitGerm : TopologicalSpace.Opens (Fin 17 → ℂ) := ⟨Metric.ball 0 1, Metric.isOpen_ball⟩

/-- The unit germ is the unit ball of the sup norm. -/
theorem g34UnitGerm_coe : (g34UnitGerm : Set (Fin 17 → ℂ)) = Metric.ball 0 1 := rfl

/-- The unit germ contains the origin (the `hgerm` binder).
Source: `Metric.mem_ball_self`. -/
theorem g34UnitGerm_zero : (0 : Fin 17 → ℂ) ∈ g34UnitGerm := Metric.mem_ball_self one_pos

/-- On the retained slit patch inside the unit germ, rescaling by the radius of the chosen slit
datum lands in the punctured unit polydisc (the `hscale` binder at `slitComparison`). Source: G34
v1.5 (weil-qsqrt3-v1.5), §8.1, Lemma 8.2 and Appendix A (the root plumbing radius, citation not
checked against the text); `G34ActualPins.slitComparison.radius_eq` and `markedRootPlumbingRadius`.
-/
theorem g34_hscale_unitGerm (u : Fin 17 → ℂ)
    (hu : u ∈ (marked_smoothing_domain retainedSmoothingW : Set (Fin 17 → ℂ)) ∩
      (g34UnitGerm : Set (Fin 17 → ℂ))) :
    (fun j ↦ u j / ((MarkedPhiPoweredTransportSplit.rootData
      G34ActualPins.slitComparison.data).radius : ℂ)) ∈ boundary_punctured 17 := by
  rw [G34ActualPins.slitComparison.radius_eq]
  have hball : ‖u‖ < 1 := mem_ball_zero_iff.mp hu.2
  intro j
  have hre : 0 < (u j).re := hu.1.2 j
  have hnorm : ‖u j‖ < 1 := lt_of_le_of_lt (norm_le_pi_norm u j) hball
  have hne : u j ≠ 0 := by
    intro h
    rw [h, Complex.zero_re] at hre
    exact lt_irrefl 0 hre
  change 0 < ‖u j / ((markedRootPlumbingRadius : ℝ) : ℂ)‖ ∧
    ‖u j / ((markedRootPlumbingRadius : ℝ) : ℂ)‖ < 1
  rw [show markedRootPlumbingRadius = 1 from rfl, Complex.ofReal_one, div_one]
  exact ⟨norm_pos_iff.mpr hne, hnorm⟩

#print axioms g34UnitGerm_zero
#print axioms g34_hscale_unitGerm

end HodgeLean.Foundations.Program.G34Native
