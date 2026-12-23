module

public import HodgeLean.Foundations.Program.PeriodBoundary.BoundaryFrameIntersectionProofs

/-! Analytic frames of a constant-rank intersection with a fixed subspace (G34 degeneration unit
U4b). Implication from an analytic independent frame on an open set of `ℂᵏ` and a fixed subspace
whose intersection with the spans has constant rank, to local analytic independent frames of the
intersection. Nothing about variations, monodromy or G34 is claimed. -/

@[expose] public section

noncomputable section
namespace HodgeLean.Foundations.Program

/-- Near each point of an open set, the intersection of the span of an analytic independent frame with a
fixed subspace has an analytic independent frame, provided the intersection has constant rank `r` there.
Source: Lang, Algebra, rev. 3rd ed., GTM 211 (2002), Ch. XIII, §4 (rank by nonvanishing minors, which
persist nearby), citation not checked against the text; Gunning–Rossi, Analytic Functions of Several
Complex Variables (1965), Ch. I (analytic functions of several variables), citation not checked against
the text; via `b63e_analytic_kernel_frame`. -/
theorem boundary_frame_inf_analytic {k m r : ℕ} {M : Type*}
    [AddCommGroup M] [Module ℂ M] [Module.Finite ℂ M]
    (W : Set (Fin k → ℂ)) (hW : IsOpen W)
    (σ : Fin m → (Fin k → ℂ) → M)
    (hσ : ∀ i, AnalyticOnNhd ℂ (fun u ↦ d1_coord M (σ i u)) W)
    (hli : ∀ u ∈ W, LinearIndependent ℂ (fun i ↦ σ i u))
    (E : Submodule ℂ M)
    (hr : ∀ u ∈ W, Module.finrank ℂ
      ↥(Submodule.span ℂ (Set.range fun i ↦ σ i u) ⊓ E) = r)
    (u₀ : Fin k → ℂ) (hu₀ : u₀ ∈ W) :
    ∃ W' : Set (Fin k → ℂ), IsOpen W' ∧ u₀ ∈ W' ∧ W' ⊆ W ∧
      ∃ τ : Fin r → (Fin k → ℂ) → M,
        (∀ i, AnalyticOnNhd ℂ (fun u ↦ d1_coord M (τ i u)) W') ∧
        ∀ u ∈ W', LinearIndependent ℂ (fun i ↦ τ i u) ∧
          Submodule.span ℂ (Set.range fun i ↦ τ i u) =
            Submodule.span ℂ (Set.range fun i ↦ σ i u) ⊓ E :=
  boundary_frame_inf_analytic_aux W hW σ hσ hli E hr u₀ hu₀

example {k m r : ℕ} {M : Type*}
    [AddCommGroup M] [Module ℂ M] [Module.Finite ℂ M]
    (W : Set (Fin k → ℂ)) (hW : IsOpen W)
    (σ : Fin m → (Fin k → ℂ) → M)
    (hσ : ∀ i, AnalyticOnNhd ℂ (fun u ↦ d1_coord M (σ i u)) W)
    (hli : ∀ u ∈ W, LinearIndependent ℂ (fun i ↦ σ i u))
    (E : Submodule ℂ M)
    (hr : ∀ u ∈ W, Module.finrank ℂ
      ↥(Submodule.span ℂ (Set.range fun i ↦ σ i u) ⊓ E) = r)
    (u₀ : Fin k → ℂ) (hu₀ : u₀ ∈ W) :
    ∃ W' : Set (Fin k → ℂ), IsOpen W' ∧ u₀ ∈ W' ∧ W' ⊆ W ∧
      ∃ τ : Fin r → (Fin k → ℂ) → M,
        (∀ i, AnalyticOnNhd ℂ (fun u ↦ d1_coord M (τ i u)) W') ∧
        ∀ u ∈ W', LinearIndependent ℂ (fun i ↦ τ i u) ∧
          Submodule.span ℂ (Set.range fun i ↦ τ i u) =
            Submodule.span ℂ (Set.range fun i ↦ σ i u) ⊓ E :=
  boundary_frame_inf_analytic W hW σ hσ hli E hr u₀ hu₀

#print axioms boundary_frame_inf_analytic

end HodgeLean.Foundations.Program
