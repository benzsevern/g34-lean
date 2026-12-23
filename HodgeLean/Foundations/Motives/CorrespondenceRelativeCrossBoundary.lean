module

public import HodgeLean.Foundations.Motives.CorrespondenceRelativeCrossChain
public import HodgeLean.Foundations.Motives.CorrespondenceFixedLeftTensorBoundary

@[expose] public section

/-! # The actual relative cross-chain boundary against an original cycle
-/
noncomputable section
open CategoryTheory Limits AlgebraicTopology.Singular
open HodgeLean.Foundations.Singular
namespace HodgeLean.Foundations.Motives
set_option maxHeartbeats 400000
set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

/-- Crossing with an actual positive-degree cycle intertwines the original
relative boundaries with the original tensor sign.
Source: Hatcher, Algebraic Topology, §3.2, relative cross products. -/
theorem rightRelativeCrossChain_boundary_cycle_succ (X : TopCat.{0}) (P : TopPair.{0})
    (p q : ℕ) (c : (rationalChains X).X (p + 1))
    (hc : ((rationalChains X).d (p + 1) p).hom c = 0) :
    (relativeBoundary ℚ (rightProductPair X P) ((p + 1) + q)).comp
        (rightRelativeCrossChain X P (p + 1) (q + 1) c).hom =
      ((-1 : ℤˣ) ^ (p + 1)) •
        (rightRelativeCrossChain X P (p + 1) q c).hom.comp (relativeBoundary ℚ P q) := by
  ext z
  let π := (relativeChainProjection ℚ P).f (q + 1)
  letI : Epi π := Cofork.IsColimit.epi
    (relativeChainProjectionComponentIsCokernelForCap ℚ P (q + 1))
  obtain ⟨v, rfl⟩ := (ModuleCat.epi_iff_surjective π).mp inferInstance z
  dsimp only [π]
  simp only [LinearMap.comp_apply, LinearMap.smul_apply]
  change relativeBoundary ℚ (rightProductPair X P) ((p + 1) + q)
      ((rightRelativeCrossChain X P (p + 1) (q + 1) c).hom
        (((relativeChainProjection ℚ P).f (q + 1)).hom v)) =
    ((-1 : ℤˣ) ^ (p + 1)) • (rightRelativeCrossChain X P (p + 1) q c).hom
      (relativeBoundary ℚ P q (((relativeChainProjection ℚ P).f (q + 1)).hom v))
  rw [rightRelativeCrossChain_projection_apply X P (p + 1) (q + 1) c v,
    relativeBoundary_projection ℚ P q v,
    rightRelativeCrossChain_projection_apply]
  let F := tensorProductComparison X P.fst ≫ relativeChainProjection ℚ (rightProductPair X P)
  have hF := congrArg (fun k => k.hom
    (tensorChainFixedLeft X P.fst (p + 1) (q + 1) c v))
    (F.comm ((p + 1) + (q + 1)) ((p + 1) + q))
  dsimp only [F, HomologicalComplex.comp_f, ModuleCat.hom_comp, LinearMap.comp_apply] at hF
  rw [tensorChainFixedLeft_boundary_cycle_succ X P.fst p q c hc v] at hF
  simp only [Units.smul_def, map_zsmul] at hF
  have hd : ((rationalChains P.fst).d (q + 1) q).hom v =
      AlgebraicTopology.Simplicial.boundary ℚ q v := rfl
  rw [hd] at hF
  convert hF using 1 <;> simp only [relativeBoundary, Nat.add_succ, Nat.add_zero]
  all_goals rfl

end HodgeLean.Foundations.Motives
