module

public import HodgeLean.Foundations.Program.PeriodBoundary.SchmidBoundedChart

@[expose] public section

/-!
# Schmid's polydisc extension clause

Checked: bounded-chart removal and frame transport give the local-frame
extension clause via `schmid_bounded_chart_aux`. The statement concerns every filtration degree,
including joint extension at intersections of boundary strata.
-/

noncomputable section
open Topology Manifold
open scoped UpperHalfPlane

namespace HodgeLean.Foundations.Program

/-- Local frames of the extended untwisted Hodge bundles on the entire
polydisc, for an integral polarized variation of arbitrary weight with
unipotent coordinate monodromies. This is the local-frame formulation of
the compact-dual extension clause, not the orbit estimate or horizontality
of the limiting orbit. The positive exponential uses inverse transport,
as in `boundary_lifted`.
Source: Schmid, Variation of Hodge Structure: The Singularities of the
Period Mapping, Invent. Math. 22 (1973), (4.12), p. 233; (8.34)--(8.35),
p. 291; local frames of the extended bundles in (4.16)--(4.17), p. 235. -/
theorem schmid_polydisc_extension_aux {n : ℕ} (hn : 0 < n)
    (V : d1_PolarizedVHS (Fin n → ℂ) (boundary_punctured n))
    (z₀ : Fin n → ℍ)
    (Λ : Submodule ℤ (V.L.fiber (boundary_cover n z₀)))
    (hΛ : ∀ j, e1_IsIntegralLattice (boundary_monodromy V z₀ j).toLinearMap Λ)
    (hT : ∀ j, IsNilpotent ((boundary_monodromy V z₀ j).toLinearMap - 1))
    (p : ℤ) (a : Fin n → ℂ) (ha : ∀ j, ‖a j‖ < 1) :
    ∃ U : TopologicalSpace.Opens (Fin n → ℂ), a ∈ U ∧
      (∀ u ∈ U, ∀ j, ‖u j‖ < 1) ∧
      ∃ σ : Fin (Module.finrank ℂ (V.F p (boundary_cover n z₀))) →
        (Fin n → ℂ) → V.L.cFiber (boundary_cover n z₀),
        (∀ i, AnalyticOnNhd ℂ (fun u ↦ d1_coord _ (σ i u)) U) ∧
        (∀ u ∈ U, LinearIndependent ℂ (fun i ↦ σ i u)) ∧
        (∀ z, (boundary_cover n z).val ∈ U →
          Submodule.span ℂ (Set.range fun i ↦ σ i (boundary_cover n z).val) =
            boundary_untwisted V z₀ z p) := by
  obtain ⟨U, haU, hU, s, e, f, C, hf, hb, hchart⟩ :=
    schmid_bounded_chart_aux hn V z₀ Λ hΛ hT p a ha
  obtain ⟨σ, hσ, hind, heq⟩ := boundary_normalCrossing_frame_transport hn _ s e
    U U.isOpen f hf C hb
  refine ⟨U, haU, hU, σ, hσ, fun u _ ↦ hind u, ?_⟩
  intro z hz
  have hnz : ∀ j, (boundary_cover n z).val j ≠ 0 := by
    intro j
    exact norm_pos_iff.mp (e1_cover (z j)).property.1
  exact (heq _ hz hnz).trans (hchart z hz)

#print axioms schmid_polydisc_extension_aux

end HodgeLean.Foundations.Program
