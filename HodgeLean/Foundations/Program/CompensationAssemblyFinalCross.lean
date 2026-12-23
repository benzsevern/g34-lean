module

public import HodgeLean.Foundations.Program.CompensationAssemblyFinalDerivation
public import HodgeLean.Foundations.Program.CompensationAssemblyFinalProduct
public import HodgeLean.Foundations.Program.CompensationAssemblySpan2Defs
public import Mathlib.LinearAlgebra.TensorProduct.Prod

@[expose] public section

/-! Determinant cup generators and their product. -/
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

theorem cqa_line_finrank (X : Over (Spec ↧ℂ)) [GrpObj X]
    [IsIntegral X.left] [Smooth X.hom] [IsProjective X.hom]
    (S : Submodule ℂ (ℂ ⊗[ℚ] HQ X 1)) (n : ℕ) (hS : Module.finrank ℂ S = n) :
    Module.finrank ℂ (cqa_line X n S) = 1 := by
  letI := (finiteBetti_abelian X).finite 1
  rw [← cqa_cupEquivC_range, LinearEquiv.finrank_map_eq]
  exact HodgeBlocks.finrank_range_exteriorPower_map_subtype_of_finrank ℂ
    (ℂ ⊗[ℚ] HQ X 1) S n hS

theorem cqa_pull_cupC_cast {X Z : Over (Spec ↧ℂ)}
    [IsIntegral X.left] [Smooth X.hom] [IsProjective X.hom]
    [IsIntegral Z.left] [Smooth Z.hom] [IsProjective Z.hom]
    (f : Z ⟶ X) {p q k : ℕ} (h : p + q = k)
    (u : ℂ ⊗[ℚ] HQ X p) (v : ℂ ⊗[ℚ] HQ X q) :
    (homPullback f k).baseChange ℂ ((cupProductOf X).cupC h u v) =
      (cupProductOf Z).cupC h ((homPullback f p).baseChange ℂ u)
        ((homPullback f q).baseChange ℂ v) := by
  induction u using TensorProduct.inductionOn with
  | add u v hu hv => simp only [map_add, LinearMap.add_apply, hu, hv]
  | tmul c u =>
    induction v using TensorProduct.inductionOn with
    | add v w hv hw => simp only [map_add, hv, hw]
    | tmul d v =>
      simp only [CupProduct.cupC_tmul, LinearMap.baseChange_tmul, spec_homPullback_cup]

theorem cqa_pull_cupMultiC {X Z : Over (Spec ↧ℂ)}
    [IsIntegral X.left] [Smooth X.hom] [IsProjective X.hom]
    [IsIntegral Z.left] [Smooth Z.hom] [IsProjective Z.hom]
    (f : Z ⟶ X) (n : ℕ) (v : Fin n → ℂ ⊗[ℚ] HQ X 1) :
    (homPullback f n).baseChange ℂ ((cupProductOf X).cupMultiC n v) =
      (cupProductOf Z).cupMultiC n (fun i => (homPullback f 1).baseChange ℂ (v i)) := by
  induction n with
  | zero =>
    simp only [CupProduct.cupMultiC_zero, LinearMap.baseChange_tmul]
    change (1 : ℂ) ⊗ₜ[ℚ] homPullback f 0 (cupUnit X) = (1 : ℂ) ⊗ₜ[ℚ] cupUnit Z
    rw [spec_homPullback_unit]
  | succ n ih =>
    rw [CupProduct.cupMultiC_succ, CupProduct.cupMultiC_succ]
    rw [cqa_pull_cupC_cast, ih]
    rfl

theorem cqa_cross_cupMultiC (A Y : Over (Spec ↧ℂ))
    [GrpObj A] [IsCommMonObj A] [IsIntegral A.left] [Smooth A.hom] [IsProjective A.hom]
    [GrpObj Y] [IsCommMonObj Y] [IsIntegral Y.left] [Smooth Y.hom] [IsProjective Y.hom]
    (m n : ℕ) (a : Fin m → ℂ ⊗[ℚ] HQ A 1) (b : Fin n → ℂ ⊗[ℚ] HQ Y 1) :
    cq8_crossC A Y m n ((cupProductOf A).cupMultiC m a) ((cupProductOf Y).cupMultiC n b) =
      (cupProductOf (A ⊗ Y)).cupMultiC (m + n)
        (Fin.append (fun i => (homPullback (fst A Y) 1).baseChange ℂ (a i))
          (fun i => (homPullback (snd A Y) 1).baseChange ℂ (b i))) := by
  simp only [cq8_crossC, LinearMap.compl₁₂_apply, cqa_pull_cupMultiC]
  exact cupC_cupMultiC_cupMultiC (cupProductOf (A ⊗ Y)) m n (m + n) rfl _ _

end HodgeLean.Foundations.Program
