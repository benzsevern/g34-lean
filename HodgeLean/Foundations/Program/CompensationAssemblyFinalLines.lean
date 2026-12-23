module

public import HodgeLean.Foundations.Program.CompensationAssemblyFinalDescent

@[expose] public section

/-! Determinant cup lines and conjugation. -/
noncomputable section
set_option maxHeartbeats 400000
set_option maxRecDepth 2048
set_option backward.isDefEq.respectTransparency false
attribute [local instance 100] LieRing.ofAssociativeRing
open CategoryTheory AlgebraicGeometry AlgebraicGeometry.ComplexPoint MonoidalCategory
open CategoryTheory.CartesianMonoidalCategory
open scoped CategoryTheory.MonObj TensorProduct
open HodgeLean.RealDefs HodgeLean.Adapters HodgeLean.Foundations HodgeLean.Papers
open HodgeLean.Foundations.Symplectic ComplexConjugate
namespace HodgeLean.Foundations.Program

theorem cqa_sigma_cupMultiC (X : Over (Spec ↧ℂ))
    [IsIntegral X.left] [Smooth X.hom] [IsProjective X.hom]
    (n : ℕ) (v : Fin n → ℂ ⊗[ℚ] HQ X 1) :
    HodgeBlocks.sigmaQ (HQ X n) ((cupProductOf X).cupMultiC n v) =
      (cupProductOf X).cupMultiC n (fun i => HodgeBlocks.sigmaQ (HQ X 1) (v i)) := by
  induction n with
  | zero =>
    simp only [CupProduct.cupMultiC_zero]
    change HodgeBlocks.sigmaQR (HQ X 0) _ = _
    rw [HodgeBlocks.sigmaQ_tmul, map_one]
  | succ n ih =>
    rw [CupProduct.cupMultiC_succ, CupProduct.sigmaQ_cupC, ih,
      CupProduct.cupMultiC_succ]
    rfl

theorem cqa_sigma_mem_line (X : Over (Spec ↧ℂ))
    [IsIntegral X.left] [Smooth X.hom] [IsProjective X.hom]
    (n : ℕ) (S : Submodule ℂ (ℂ ⊗[ℚ] HQ X 1))
    (x : ℂ ⊗[ℚ] HQ X n) (hx : x ∈ cqa_line X n S) :
    HodgeBlocks.sigmaQ (HQ X n) x ∈
      cqa_line X n (S.map (HodgeBlocks.sigmaQ (HQ X 1))) := by
  induction hx using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨v, hv, rfl⟩ := hx
    rw [cqa_sigma_cupMultiC]
    exact Submodule.subset_span ⟨_, fun i => Submodule.mem_map_of_mem (hv i), rfl⟩
  | zero => rw [map_zero]; exact Submodule.zero_mem _
  | add x y hx hy ihx ihy => rw [map_add]; exact Submodule.add_mem _ ihx ihy
  | smul c x hx ih => rw [map_smulₛₗ]; exact Submodule.smul_mem _ _ ih

end HodgeLean.Foundations.Program
