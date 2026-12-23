module
-- shake: keep-all

public import HodgeLean.Foundations.Program.G34Native.MarkedLeafBraidProofs

/-! Implication from a split isometric marking to rank and positivity of the actual
marked Hodge plane, and from ambient transport with a turn computation to the
matrix action in the reference marking. -/

@[expose] public section

noncomputable section
open scoped BigOperators Matrix TensorProduct
open HodgeLean.Papers HodgeLean.RealDefs HodgeLean.Adapters
namespace HodgeLean.Foundations.Program.G34Native

section

local notation "MarkedFiber" => markedPrintedGeometricPrymFamily.toPrymFamily.fiber
local notation "Eigen" => (HodgeBlocks.WeilAction.omegaC 3)
local notation "Block" => (Fin 4 → ℂ)
local notation "Ambient" => (Fin 4 ⊕ Fin 4 → ℂ)
local notation "Braid" => (FundamentalGroup _
  (marked_plumbing_configuration marked_plumbing_basepoint))
local notation "positive" => (fun j : Fin 17 ↦
  marked_plumbing_braid marked_plumbing_basepoint (FundamentalGroup.fromPath
    (Path.Homotopic.Quotient.mk (marked_plumbing_positiveLoop j))))

/-- The marked Hodge plane has rank four and is positive in split isometric coordinates.
Source: G34 v1.5, Theorem 6.2; `weil_member_hodge_dimensions` and
`weil_positive_plane_of_polarization`. -/
theorem marked_smoothing_plane_rank_positive
    (s : PrintedCoverIndex)
    (mark : (Block × Block) ≃ₗ[ℂ]
      Module.End.eigenspace ((MarkedFiber s).W.J.baseChange ℂ) Eigen)
    (hsplit : ∀ v,
      let x := (Module.End.eigenspace ((MarkedFiber s).W.J.baseChange ℂ) Eigen).subtype (mark v)
      (Complex.I * ((polarizationForm (torusCohomology_cupProductOf (MarkedFiber s).X)
        (g34h_fiber_polarized markedPrintedGeometricPrymFamily.toPrymFamily s).nondegenerate
        ).baseChange ℂ x (HodgeBlocks.sigmaQ _ x))).re =
          (∑ i, Complex.normSq (v.1 i)) - ∑ i, Complex.normSq (v.2 i)) :
    Module.finrank ℂ (marked_smoothing_plane s Eigen mark) = 4 ∧
      ∀ v ∈ marked_smoothing_plane s Eigen mark, v ≠ 0 →
        ∑ i, Complex.normSq (v.2 i) < ∑ i, Complex.normSq (v.1 i) :=
  marked_smoothing_plane_rank_positive_aux s mark hsplit

example
    (s : PrintedCoverIndex)
    (mark : (Block × Block) ≃ₗ[ℂ]
      Module.End.eigenspace ((MarkedFiber s).W.J.baseChange ℂ) Eigen)
    (hsplit : ∀ v,
      let x := (Module.End.eigenspace ((MarkedFiber s).W.J.baseChange ℂ) Eigen).subtype (mark v)
      (Complex.I * ((polarizationForm (torusCohomology_cupProductOf (MarkedFiber s).X)
        (g34h_fiber_polarized markedPrintedGeometricPrymFamily.toPrymFamily s).nondegenerate
        ).baseChange ℂ x (HodgeBlocks.sigmaQ _ x))).re =
          (∑ i, Complex.normSq (v.1 i)) - ∑ i, Complex.normSq (v.2 i)) :
    Module.finrank ℂ (marked_smoothing_plane s Eigen mark) = 4 ∧
      ∀ v ∈ marked_smoothing_plane s Eigen mark, v ≠ 0 →
        ∑ i, Complex.normSq (v.2 i) < ∑ i, Complex.normSq (v.1 i) :=
  marked_smoothing_plane_rank_positive s mark hsplit

/-- Express the ambient braid transport on the marked reference eigenspace in matrix
coordinates and read the upper-right block of each positive turn.
Source: G34 v1.5, Lemmas 8.2–8.3 and Appendix A; `g34b_N` and `Matrix.toLinAlgEquiv'`. -/
theorem marked_plumbing_geometric_matrix_action
    (mark : Ambient ≃ₗ[ℂ]
      Module.End.eigenspace ((MarkedFiber printedCoverBase).W.J.baseChange ℂ) Eigen)
    (transport : Braid →* ((Module.End.eigenspace ((MarkedFiber printedCoverBase).W.J.baseChange ℂ) Eigen) ≃ₗ[ℂ]
      (Module.End.eigenspace ((MarkedFiber printedCoverBase).W.J.baseChange ℂ) Eigen)))
    (hturn : ∀ j (x : Ambient),
      mark.symm (transport (positive j) (mark x)) =
        x + Sum.elim (Matrix.toLin' ((g34b_X j).map hp_embed) (x ∘ Sum.inr)) 0) :
    ∃ ρ : Braid →* Matrix (Fin 4 ⊕ Fin 4) (Fin 4 ⊕ Fin 4) ℂ,
      (∀ b x, mark (Matrix.toLin' (ρ b) x) = transport b (mark x)) ∧
      ∀ j, ρ (positive j) = 1 + (g34b_N j).map hp_embed :=
  marked_plumbing_geometric_matrix_action_aux mark transport hturn

example
    (mark : Ambient ≃ₗ[ℂ]
      Module.End.eigenspace ((MarkedFiber printedCoverBase).W.J.baseChange ℂ) Eigen)
    (transport : Braid →* ((Module.End.eigenspace ((MarkedFiber printedCoverBase).W.J.baseChange ℂ) Eigen) ≃ₗ[ℂ]
      (Module.End.eigenspace ((MarkedFiber printedCoverBase).W.J.baseChange ℂ) Eigen)))
    (hturn : ∀ j (x : Ambient),
      mark.symm (transport (positive j) (mark x)) =
        x + Sum.elim (Matrix.toLin' ((g34b_X j).map hp_embed) (x ∘ Sum.inr)) 0) :
    ∃ ρ : Braid →* Matrix (Fin 4 ⊕ Fin 4) (Fin 4 ⊕ Fin 4) ℂ,
      (∀ b x, mark (Matrix.toLin' (ρ b) x) = transport b (mark x)) ∧
      ∀ j, ρ (positive j) = 1 + (g34b_N j).map hp_embed :=
  marked_plumbing_geometric_matrix_action mark transport hturn

end

end HodgeLean.Foundations.Program.G34Native
