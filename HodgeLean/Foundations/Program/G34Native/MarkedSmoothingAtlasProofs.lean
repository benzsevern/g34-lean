module

public import HodgeLean.Foundations.Program.G34Native.MarkedSmoothingAtlasDefs

@[expose] public section

noncomputable section
namespace HodgeLean.Foundations.Program.G34Native

theorem smoothing_atlas_pullback_aux
    {n : ℕ} {Label : Type*}
    (U : TopologicalSpace.Opens (Fin n → ℂ)) (hU0 : (0 : Fin n → ℂ) ∈ U)
    (e : Fin n → ℕ) (he : ∀ j, 0 < e j)
    (ordered : U → Label → OnePoint ℂ)
    (hsmooth : ∀ u : U, (∀ j, u.val j ≠ 0) → Function.Injective (ordered u)) :
    (0 : Fin n → ℂ) ∈ smoothing_power_neighborhood U e ∧
      ∃ branch : {w : Fin n → ℂ // w ∈ smoothing_power_neighborhood U e ∧
          w ∈ boundary_positiveSlit n} → Label → OnePoint ℂ,
        (∀ t, Function.Injective (branch t)) ∧
        ∀ t, branch t = ordered ⟨fun j ↦ t.val j ^ e j, t.property.1⟩ := by
  refine ⟨?_, fun t ↦ ordered ⟨fun j ↦ t.val j ^ e j, t.property.1⟩, ?_, fun _ ↦ rfl⟩
  · change (fun j ↦ (0 : ℂ) ^ e j) ∈ U
    have hzero : (fun j ↦ (0 : ℂ) ^ e j) = 0 :=
      funext fun j ↦ zero_pow (Nat.ne_of_gt (he j))
    rw [hzero]
    exact hU0
  · intro t
    apply hsmooth
    intro j
    have hpos : ∀ k, 0 < (t.val k).re := t.property.2
    exact pow_ne_zero (e j) (boundary_positive_coordinate_ne_zero (hpos j))

#print axioms smoothing_atlas_pullback_aux

end HodgeLean.Foundations.Program.G34Native
