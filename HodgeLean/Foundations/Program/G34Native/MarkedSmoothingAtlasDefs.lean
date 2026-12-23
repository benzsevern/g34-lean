module

public import Mathlib.Topology.Compactification.OnePoint.Basic
public import HodgeLean.Foundations.Program.G34Native.BoundaryRecordOnPositiveSlit

@[expose] public section

noncomputable section
namespace HodgeLean.Foundations.Program.G34Native

/-- Pull back the original chart neighbourhood by the coordinate powers.
Source: G34 v1.5, Lemma 8.2, local base change in smoothing coordinates. -/
def smoothing_power_neighborhood {n : ℕ}
    (U : TopologicalSpace.Opens (Fin n → ℂ)) (e : Fin n → ℕ) :
    TopologicalSpace.Opens (Fin n → ℂ) :=
  ⟨(fun w : Fin n → ℂ ↦ fun j ↦ w j ^ e j) ⁻¹' (U : Set (Fin n → ℂ)),
    U.isOpen.preimage (continuous_pi fun j ↦ (continuous_apply j).pow (e j))⟩

example {n : ℕ} (U : TopologicalSpace.Opens (Fin n → ℂ)) (e : Fin n → ℕ)
    (w : Fin n → ℂ) :
    w ∈ smoothing_power_neighborhood U e ↔ (fun j ↦ w j ^ e j) ∈ U :=
  Iff.rfl

end HodgeLean.Foundations.Program.G34Native
