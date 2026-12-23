module
-- shake: keep-all

public import HodgeLean.Foundations.Program.G34Native.MarkedFullSlitFrameDefs
public import HodgeLean.Foundations.Program.PeriodBoundary.BoundaryGraphColumns
public import HodgeLean.Foundations.Program.PeriodBoundary.SchmidPolydiscExtension

public section

noncomputable section
open HodgeLean.Papers
open scoped UpperHalfPlane

namespace HodgeLean.Foundations.Program.G34Native.MarkedFullSlitColumns

set_option maxHeartbeats 400000 in
theorem hasColumns_of_graph_chart_aux
    {W : TopologicalSpace.Opens (Fin 17 → ℂ)} {s : marked_smoothing_domain W → PrintedCoverIndex}
    (D : MarkedDiagonalIntegralData W s)
    (hu : ∀ j, IsNilpotent
      ((boundary_monodromy D.variation (fun _ ↦ D.reference) j).toLinearMap - 1))
    (hslit : ∀ t : marked_smoothing_domain W,
      MarkedFullSlitFrame.pullback D t.val ∈ boundary_punctured 17)
    (hgraph : ∃ π : D.variation.L.cFiber (boundary_cover 17 fun _ ↦ D.reference) →ₗ[ℂ]
        (Fin (Module.finrank ℂ (D.variation.F 1 (boundary_cover 17 fun _ ↦ D.reference))) → ℂ),
      (∀ z, Disjoint (boundary_untwisted D.variation (fun _ ↦ D.reference) z 1)
        (LinearMap.ker π)) ∧
      ∃ U₀ : TopologicalSpace.Opens (Fin 17 → ℂ), (0 : Fin 17 → ℂ) ∈ U₀ ∧
        ∃ τ : Fin (Module.finrank ℂ (D.variation.F 1 (boundary_cover 17 fun _ ↦ D.reference))) →
            (Fin 17 → ℂ) → D.variation.L.cFiber (boundary_cover 17 fun _ ↦ D.reference),
          (∀ i, AnalyticOnNhd ℂ (fun u ↦ d1_coord _ (τ i u)) U₀) ∧
          (∀ z, (boundary_cover 17 z).val ∈ U₀ →
            Submodule.span ℂ (Set.range fun i ↦ τ i (boundary_cover 17 z).val) =
              boundary_untwisted D.variation (fun _ ↦ D.reference) z 1) ∧
          LinearIndependent ℂ (fun i ↦ π (τ i 0))) :
    MarkedFullSlitFrame.HasColumns D := by
  classical
  obtain ⟨π, htrans, U₀, h0, τ, hτ, hτspan, hτ0⟩ := hgraph
  -- The part of the origin chart where the chart matrix of the origin columns is invertible.
  have hcont : ContinuousOn
      (fun u ↦ (BoundaryGraphColumnsProofs.chartMatrix π τ u).det) U₀ := fun u hu ↦
    (BoundaryGraphColumnsProofs.det_analyticAt
      (BoundaryGraphColumnsProofs.chartMatrix_entry_analyticAt
        fun k ↦ hτ k u hu)).continuousAt.continuousWithinAt
  let U₁ : TopologicalSpace.Opens (Fin 17 → ℂ) :=
    ⟨U₀ ∩ (fun u ↦ (BoundaryGraphColumnsProofs.chartMatrix π τ u).det) ⁻¹' {0}ᶜ,
      hcont.isOpen_inter_preimage U₀.isOpen isOpen_compl_singleton⟩
  have h01 : (0 : Fin 17 → ℂ) ∈ U₁ :=
    ⟨h0, BoundaryGraphColumnsProofs.chartMatrix_det_ne_zero hτ0⟩
  obtain ⟨σ, hσ, hind, hspan, -⟩ := boundary_graph_columns
    (fun z ↦ boundary_untwisted D.variation (fun _ ↦ D.reference) z 1) π
    (U₁ ⊔ boundary_punctured 17) U₁
    (fun u hu hp ↦ (TopologicalSpace.Opens.mem_sup.mp hu).resolve_right hp)
    τ (fun i u hu ↦ hτ i u hu.1)
    (fun u hu ↦ BoundaryGraphColumnsProofs.linearIndependent_of_det_ne_zero hu.2)
    (fun z hz ↦ hτspan z hz.1)
    (fun a _ ha ↦ by
      obtain ⟨Ua, haU, -, σ, hσ, hind, hspan⟩ := schmid_polydisc_extension_aux (by norm_num)
        D.variation (fun _ ↦ D.reference) (D.lattice _)
        (fun j ↦ ⟨D.lattice_fg _, D.lattice_span _, fun x hx ↦
          D.lattice_flat _ _ (Path.Homotopic.Quotient.mk
            (boundary_loop (fun _ ↦ D.reference) j)) x hx⟩)
        hu 1 a (fun j ↦ (ha j).2)
      exact ⟨Ua, haU, σ, hσ, hind, hspan⟩)
    (fun z _ ↦ htrans z)
  exact ⟨U₁ ⊔ boundary_punctured 17, TopologicalSpace.Opens.mem_sup.mpr (Or.inl h01),
    fun t ↦ TopologicalSpace.Opens.mem_sup.mpr (Or.inr (hslit t)), σ, hσ, hind, hspan⟩

#print axioms hasColumns_of_graph_chart_aux

end HodgeLean.Foundations.Program.G34Native.MarkedFullSlitColumns
