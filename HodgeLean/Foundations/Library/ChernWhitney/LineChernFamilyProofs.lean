module

public import HodgeLean.Foundations.Library.ChernWhitney.LineChernAnalytificationDefs
import HodgeLean.Foundations.Library.ChernWhitney.CoreUnitRescaling
import HodgeLean.Foundations.Library.ChernWhitney.LineChernFibrewiseEquiv

/-! # Proof target for continuous families of line cores -/

public section

open HodgeLean.Foundations.BundleResolution

namespace HodgeLean.Foundations.Library.ChernWhitney

theorem isLocallyConstant_lineFirstChern_of_continuousCores_aux
    {B T I : Type} [TopologicalSpace B] [TopologicalSpace T] [CompactSpace T] [T2Space T]
    (core : B → VectorBundleCore ℂ T (Fin 1 → ℂ) I)
    (hbase : ∀ i, IsOpen {p : B × T | p.2 ∈ (core p.1).baseSet i})
    (hcoord : ∀ i j, ContinuousOn (fun p : B × T ↦ (core p.1).coordChange i j p.2)
      {p : B × T | p.2 ∈ (core p.1).baseSet i ∩ (core p.1).baseSet j}) :
    IsLocallyConstant (fun b ↦ lineFirstChern (lineOfCore (core b))) := by
  rw [IsLocallyConstant.iff_eventually_eq]
  intro b₀
  filter_upwards [eventually_exists_unitRescaling_of_continuousCores core hbase hcoord b₀]
    with b ⟨u, hu, hu'⟩
  exact (lineFirstChern_eq_of_fibrewiseLinearEquiv (lineOfCore (core b₀))
    (lineOfCore (core b)) (fun t ↦ LinearEquiv.smulOfUnit (u t)) hu hu').symm

#print axioms isLocallyConstant_lineFirstChern_of_continuousCores_aux

end HodgeLean.Foundations.Library.ChernWhitney
