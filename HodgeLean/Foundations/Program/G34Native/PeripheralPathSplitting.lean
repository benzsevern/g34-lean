module

public import HodgeLean.Foundations.Program.G34Native.PeripheralSpherePresentation

@[expose] public section

/-! # Splitting a path while retaining both parameter ranges -/
set_option maxHeartbeats 400000
noncomputable section
namespace HodgeLean.Foundations.Program.G34Native

/-- Split a path at an actual parameter and retain the homotopy to the original path. -/
theorem peripheral_split_path {X : Type} [TopologicalSpace X] {x y : X}
    (p : Path x y) (u : unitInterval) :
    ∃ d : Path x (p u), ∃ e : Path (p u) y,
      (∀ t, ∃ s : unitInterval, s ≤ u ∧ d t = p s) ∧
      (∀ t, ∃ s : unitInterval, u ≤ s ∧ e t = p s) ∧
      (d.trans e).Homotopic p := by
  let d := (p.subpath 0 u).cast p.source.symm rfl
  let e := (p.subpath u 1).cast rfl p.target.symm
  refine ⟨d, e, ?_, ?_, ?_⟩
  · intro t
    have h : d t ∈ Set.range (p.subpath 0 u) := ⟨t, rfl⟩
    rw [Path.range_subpath_of_le _ _ _ (show (0 : unitInterval) ≤ u from u.property.1)] at h
    obtain ⟨s, hs, heq⟩ := h
    exact ⟨s, hs.2, heq.symm⟩
  · intro t
    have h : e t ∈ Set.range (p.subpath u 1) := ⟨t, rfl⟩
    rw [Path.range_subpath_of_le _ _ _ (unitInterval.le_one u)] at h
    obtain ⟨s, hs, heq⟩ := h
    exact ⟨s, hs.1, heq.symm⟩
  · have h := (Path.Homotopic.subpath_trans_subpath p 0 u 1).pathCast
      p.source.symm p.target.symm
    rw [Path.subpath_zero_one] at h
    exact h

#print axioms peripheral_split_path
end HodgeLean.Foundations.Program.G34Native
