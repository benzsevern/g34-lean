module
-- shake: keep-all

public import HodgeLean.Foundations.Program.G34Native.MarkedInteriorSmoothingDefs
public import HodgeLean.Foundations.Program.G34Native.MarkedPhiInputs
public import HodgeLean.Foundations.Program.G34Native.MarkedPlumbingMeridian
public import HodgeLean.Foundations.Program.G34Native.PrintedParabolicRepresentation
import HodgeLean.Foundations.Program.WeilPeriod.WeilMemberHodgeDimensions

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

theorem marked_smoothing_plane_rank_positive_aux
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
        ∑ i, Complex.normSq (v.2 i) < ∑ i, Complex.normSq (v.1 i) := by
  let P := MarkedFiber s
  let E := Module.End.eigenspace (P.W.J.baseChange ℂ) Eigen
  let φ := E.subtype ∘ₗ mark.toLinearMap
  let hP := g34h_fiber_polarized markedPrintedGeometricPrymFamily.toPrymFamily s
  have hinj : Function.Injective φ := E.subtype_injective.comp mark.injective
  refine ⟨?_, weil_positive_plane_of_polarization P hP φ hinj hsplit⟩
  let F := b60c_F P
  change Module.finrank ℂ (F.comap φ) = 4
  have hmap : (F.comap φ).map φ = E ⊓ F := by
    change ((F.comap E.subtype).comap mark.toLinearMap).map
      (E.subtype ∘ₗ mark.toLinearMap) = E ⊓ F
    rw [Submodule.map_comp, Submodule.map_comap_eq_of_surjective mark.surjective,
      Submodule.map_comap_subtype]
  rw [(Submodule.equivMapOfInjective φ hinj (F.comap φ)).finrank_eq, hmap]
  exact (weil_member_hodge_dimensions P hP).2.1

private theorem matrix_action_of_marking
    {G E ι : Type*} [Monoid G] [AddCommGroup E] [Module ℂ E] [Fintype ι] [DecidableEq ι]
    (mark : (ι → ℂ) ≃ₗ[ℂ] E) (transport : G →* (E ≃ₗ[ℂ] E))
    (turn : Fin 17 → G) (M : Fin 17 → Matrix ι ι ℂ)
    (hturn : ∀ j x, mark.symm (transport (turn j) (mark x)) = Matrix.toLin' (M j) x) :
    ∃ ρ : G →* Matrix ι ι ℂ,
      (∀ b x, mark (Matrix.toLin' (ρ b) x) = transport b (mark x)) ∧
      ∀ j, ρ (turn j) = M j := by
  let action : G →* Module.End ℂ (ι → ℂ) :=
    { toFun := fun b => mark.symm.toLinearMap ∘ₗ
        (transport b).toLinearMap ∘ₗ mark.toLinearMap
      map_one' := by
        rw [map_one]
        apply LinearMap.ext
        intro x
        exact mark.symm_apply_apply x
      map_mul' := by
        intro b c
        rw [map_mul]
        apply LinearMap.ext
        intro x
        change mark.symm (transport b (transport c (mark x))) =
          mark.symm (transport b (mark (mark.symm (transport c (mark x)))))
        rw [mark.apply_symm_apply] }
  let matrixEquiv := Matrix.toLinAlgEquiv' (R := ℂ) (n := ι)
  let ρ := matrixEquiv.symm.toMonoidHom.comp action
  have hmatrix (b : G) : Matrix.toLin' (ρ b) = action b :=
    matrixEquiv.apply_symm_apply (action b)
  refine ⟨ρ, ?_, ?_⟩
  · intro b x
    rw [hmatrix]
    exact mark.apply_symm_apply (transport b (mark x))
  · intro j
    apply Matrix.toLin'.injective
    rw [hmatrix]
    exact LinearMap.ext (hturn j)

theorem marked_plumbing_geometric_matrix_action_aux
    (mark : Ambient ≃ₗ[ℂ]
      Module.End.eigenspace ((MarkedFiber printedCoverBase).W.J.baseChange ℂ) Eigen)
    (transport : Braid →* ((Module.End.eigenspace ((MarkedFiber printedCoverBase).W.J.baseChange ℂ) Eigen) ≃ₗ[ℂ]
      (Module.End.eigenspace ((MarkedFiber printedCoverBase).W.J.baseChange ℂ) Eigen)))
    (hturn : ∀ j (x : Ambient),
      mark.symm (transport (positive j) (mark x)) =
        x + Sum.elim (Matrix.toLin' ((g34b_X j).map hp_embed) (x ∘ Sum.inr)) 0) :
    ∃ ρ : Braid →* Matrix (Fin 4 ⊕ Fin 4) (Fin 4 ⊕ Fin 4) ℂ,
      (∀ b x, mark (Matrix.toLin' (ρ b) x) = transport b (mark x)) ∧
      ∀ j, ρ (positive j) = 1 + (g34b_N j).map hp_embed := by
  refine matrix_action_of_marking mark transport positive
    (fun j => 1 + (g34b_N j).map hp_embed) ?_
  intro j x
  have hblock : (g34b_N j).map hp_embed =
      Matrix.fromBlocks 0 ((g34b_X j).map hp_embed) 0 0 := by
    simp only [g34b_N, Matrix.fromBlocks_map, Matrix.map_zero _ (map_zero hp_embed)]
  rw [hturn, hblock]
  simp only [Matrix.toLin'_apply, Matrix.add_mulVec, Matrix.one_mulVec,
    Matrix.fromBlocks_mulVec, Matrix.zero_mulVec, zero_add, add_zero]

#print axioms marked_smoothing_plane_rank_positive_aux
#print axioms marked_plumbing_geometric_matrix_action_aux

end

end HodgeLean.Foundations.Program.G34Native
