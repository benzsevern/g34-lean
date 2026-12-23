module

public import HodgeLean.Foundations.Program.G34Native.BoundaryPeriodCubeOverlapDefs
public import HodgeLean.Foundations.Program.G34Native.Assembly.G34PaperModuliA2WU0
public import HodgeLean.Foundations.Library.Hilbert.EmbeddedFramedLocusDefs
public import HodgeLean.Foundations.Library.Hilbert.EvaluationsOverHolomorphic
public import HodgeLean.Foundations.Library.Analytic.ComplexAnalyticSpaceDefs
public import HodgeLean.Foundations.Program.WeilPeriod.WeilPeriodThetaRank

/-! # Proofs for the C1.3 C3a interface: frame rank and holomorphic evaluations -/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory HodgeLean.Papers
open HodgeLean.Foundations.Analytic
open HodgeLean.Foundations.Library.Hilbert.EmbeddedFramedLocus
open HodgeLean.Foundations.Program.G34Native.BoundaryPeriodTorus (graphCubeFrameAt)
open scoped ContDiff Manifold

namespace HodgeLean.Foundations.Program.G34Native.G34CTrimInterfaceProofs

open G34PaperModuliA2W

local notation "Model" => (Fin (4 ^ 2) → ℂ)
local notation "Retained(" q ", " s ")" => {w // q w s ≠ 0}

/-- Proofs for the frame rank of the chosen cubic chart. -/
theorem g34_graphCubeFrameAt_rank_aux (b : wtr_Domain 4) : (graphCubeFrameAt b).n = g34N := by
  have hbasis := Module.finrank_eq_card_basis
    ((graphCubeFrameAt b).basis ⟨b, (graphCubeFrameAt b).center_mem⟩)
  have hrank := weil_period_thetaSections_finrank (weil_period_diag 3 1)
    (BoundaryPeriodTorus.filtration b) (BoundaryPeriodTorus.graphPolarization_weightOne b)
    (BoundaryPeriodTorus.graphPolarization_riemann b) 3 (by norm_num)
  have hprod : ∏ i : Fin 4 ⊕ Fin 4, (weil_period_diag 3 1 i).natAbs = 1 := by
    apply Finset.prod_eq_one
    intro i _
    rcases g34_riemannForm_diag i with h | h <;> simp [h]
  have h := hrank.symm.trans hbasis
  simp only [Fintype.card_sum, Fintype.card_fin, hprod] at h
  change _ = 6560
  omega

/-- Proofs for the holomorphic retained evaluations (adapter (b)). -/
theorem g34_retainedEvaluations_holomorphic_aux {b : wtr_Domain 4}
    {W₀ : TopologicalSpace.Opens (graphCubeFrameAt b).domain}
    {R₀ : Type} [CommRing R₀] [Algebra ℂ R₀] {q₀ : W₀ → R₀ →ₐ[ℂ] ℂ}
    (hhol : ∀ x, MDifferentiable 𝓘(ℂ, Model) 𝓘(ℂ, ℂ) (fun w : W₀ ↦ q₀ w x))
    (s : R₀) (q_s : Retained(q₀, s) → Localization.Away s →ₐ[ℂ] ℂ)
    (hq : EvaluationsOver (IsScalarTower.toAlgHom ℂ R₀ (Localization.Away s))
      (fun w ↦ q₀ w.val) q_s) :
    IsOpen {w : W₀ | q₀ w s ≠ 0} ∧
      ∀ r : Localization.Away s,
        (an_manifoldSpace Model W₀).IsHolFun (fun x : {w : W₀ | q₀ w s ≠ 0} ↦ q_s x r) :=
  evaluationsOver_away_holomorphic hhol s q_s hq

end HodgeLean.Foundations.Program.G34Native.G34CTrimInterfaceProofs
