module

public import HodgeLean.Foundations.Program.G34Native.PeripheralSeparatedPlaneConfiguration
public import HodgeLean.Foundations.Program.G34Native.PeripheralSpherePresentation

@[expose] public section

/-! # Matching arbitrary finite plane configurations with translation germs -/
set_option maxHeartbeats 400000
noncomputable section
open Filter Topology
namespace HodgeLean.Foundations.Program.G34Native

/-- Two finite injective plane configurations are related by a homeomorphism that
is a translation near every prescribed point.
Source: `RiemannRochTop_finite_complex_scaling`; the three coordinate shears. -/
theorem peripheral_plane_configuration {ι : Type} [Fintype ι]
    (a b : ι → ℂ) (ha : Function.Injective a) (hb : Function.Injective b) :
    ∃ e : ℂ ≃ₜ ℂ, ∀ i, e (a i) = b i ∧
      e =ᶠ[𝓝 (a i)] (fun z => z + (b i - a i)) := by
  obtain ⟨c, hc, hs⟩ := RiemannRochTop_finite_complex_scaling
    (Set.range a ∪ Set.range b) ((Set.finite_range a).union (Set.finite_range b))
  have ha' : Function.Injective (fun i => (c * a i).re) := by
    intro i j hij
    apply ha
    apply mul_left_cancel₀ hc
    exact hs ⟨a i, Or.inl ⟨i, rfl⟩, rfl⟩ ⟨a j, Or.inl ⟨j, rfl⟩, rfl⟩ hij
  have hb' : Function.Injective (fun i => (c * b i).re) := by
    intro i j hij
    apply hb
    apply mul_left_cancel₀ hc
    exact hs ⟨b i, Or.inr ⟨i, rfl⟩, rfl⟩ ⟨b j, Or.inr ⟨j, rfl⟩, rfl⟩ hij
  obtain ⟨P, hP⟩ := peripheral_separated_plane_configuration
    (fun i => c * a i) (fun i => c * b i) ha' hb'
  let S := Homeomorph.mulLeft₀ c hc
  let e := (S.trans P).trans S.symm
  refine ⟨e, ?_⟩
  intro i
  have H := (hP i).2.comp_tendsto (S.continuous.continuousAt (x := a i)).tendsto
  have H' : e =ᶠ[𝓝 (a i)] (fun z => z + (b i - a i)) := by
    filter_upwards [H] with z hz
    change P (c * z) = c * z + (c * b i - c * a i) at hz
    change c⁻¹ * P (c * z) = z + (b i - a i)
    rw [hz]
    calc
      c⁻¹ * (c * z + (c * b i - c * a i)) =
          c⁻¹ * c * (z + (b i - a i)) := by ring
      _ = z + (b i - a i) := by rw [inv_mul_cancel₀ hc, one_mul]
  refine ⟨?_, H'⟩
  simpa only [add_sub_cancel] using H'.eq_of_nhds

#print axioms peripheral_plane_configuration
end HodgeLean.Foundations.Program.G34Native
