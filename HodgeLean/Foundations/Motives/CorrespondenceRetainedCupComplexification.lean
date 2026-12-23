module

public import HodgeLean.Foundations.Motives.CorrespondenceRetainedCupDeRhamProduct
public import HodgeLean.Foundations.Motives.CorrespondenceHolomorphicComplexBilinearProduct
public import HodgeLean.RealDefs.HodgeStructure

@[expose] public section

/-! # Actual cup comparison after complexification
-/
noncomputable section
open CategoryTheory AlgebraicGeometry AlgebraicGeometry.ComplexPoint
open HodgeLean.RealDefs HodgeLean.Adapters
open scoped TensorProduct
namespace HodgeLean.Foundations.Motives
set_option maxHeartbeats 400000
set_option backward.isDefEq.respectTransparency false

/-- The actual complexified rational cup maps to the same holomorphic hypercohomology product. -/
theorem retainedCup_complexified_deRham_product (X : Over (Spec ↧ℂ))
    [IsIntegral X.left] [Smooth X.hom] [IsProjective X.hom]
    (n m : ℕ) (a : ℂ ⊗[ℚ] HQ X n) (b : ℂ ⊗[ℚ] HQ X m) :
    bettiDeRhamHQ X (n + m) ((cupProductOf X).cupC rfl a b) =
      holomorphicHypercohomologyProduct X n m (bettiDeRhamHQ X n a) (bettiDeRhamHQ X m b) := by
  induction a using TensorProduct.inductionOn with
  | tmul z a =>
    induction b using TensorProduct.inductionOn with
    | tmul w b =>
      rw [CupProduct.cupC_tmul, bettiDeRhamHQ_tmul, bettiDeRhamHQ_tmul, bettiDeRhamHQ_tmul,
        holomorphicHypercohomologyProduct_smul_left, holomorphicHypercohomologyProduct_smul_right,
        smul_smul, retainedCup_deRham_product]
    | add b b' hb hb' => simp only [map_add, LinearMap.add_apply, hb, hb']
  | add a a' ha ha' => simp only [map_add, LinearMap.add_apply, ha, ha']

end HodgeLean.Foundations.Motives
