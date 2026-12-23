module

public import HodgeLean.Foundations.Motives.CorrespondenceRelativeCrossBoundary
public import HodgeLean.Foundations.Motives.CorrespondenceFixedLeftTensorBoundaryZero

@[expose] public section

/-! # Relative cross chains on zero-dimensional input chains
-/
noncomputable section
open CategoryTheory Limits AlgebraicTopology.Singular
open HodgeLean.Foundations.Singular
namespace HodgeLean.Foundations.Motives
set_option maxHeartbeats 400000
set_option maxRecDepth 4000
set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

/-- Crossing a relative zero-chain with an actual positive-degree cycle
produces a cycle in the original relative product complex. -/
theorem rightRelativeCrossChain_boundary_zero (X : TopCat.{0}) (P : TopPair.{0})
    (p : ℕ) (c : (rationalChains X).X (p + 1))
    (hc : ((rationalChains X).d (p + 1) p).hom c = 0) :
    (relativeBoundary ℚ (rightProductPair X P) p).comp
      (rightRelativeCrossChain X P (p + 1) 0 c).hom = 0 := by
  ext z
  let π := (relativeChainProjection ℚ P).f 0
  letI : Epi π := Cofork.IsColimit.epi
    (relativeChainProjectionComponentIsCokernelForCap ℚ P 0)
  obtain ⟨v, rfl⟩ := (ModuleCat.epi_iff_surjective π).mp inferInstance z
  dsimp only [π, LinearMap.comp_apply]
  rw [rightRelativeCrossChain_projection_apply X P (p + 1) 0 c v]
  let F := tensorProductComparison X P.fst ≫ relativeChainProjection ℚ (rightProductPair X P)
  have hF := congrArg (fun k => k.hom (tensorChainFixedLeft X P.fst (p + 1) 0 c v))
    (F.comm ((p + 1) + 0) p)
  dsimp only [F, HomologicalComplex.comp_f, ModuleCat.hom_comp, LinearMap.comp_apply] at hF
  rw [tensorChainFixedLeft_boundary_zero X P.fst p c hc v, map_zero] at hF
  convert hF using 1 <;> simp only [relativeBoundary, Nat.add_zero, map_zero, LinearMap.zero_apply]
  all_goals rfl

end HodgeLean.Foundations.Motives
