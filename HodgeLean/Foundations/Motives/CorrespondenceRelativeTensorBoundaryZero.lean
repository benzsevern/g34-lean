module

public import HodgeLean.Foundations.Motives.CorrespondenceRelativeTensorProjection
public import HodgeLean.Foundations.Motives.CorrespondenceFixedLeftTensorBoundaryZero
public import HodgeLean.Foundations.Port.AlgebraicTopology.Singular.Cap.Relative

@[expose] public section

/-! # Original relative tensor boundaries in terminal input degree
-/
noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicTopology.Singular
open HodgeLean.Foundations.Singular
namespace HodgeLean.Foundations.Motives
set_option maxHeartbeats 400000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

/-- Tensoring the original positive-degree cycle with any relative zero-chain
has zero outgoing boundary in the original tensor quotient.
Source: Hatcher, Algebraic Topology, §3.2, boundary of a cross product. -/
theorem rightRelativeTensorFixedLeft_boundary_zero (X : TopCat.{0}) (P : TopPair.{0})
    (p : ℕ) (c : (rationalChains X).X (p + 1))
    (hc : ((rationalChains X).d (p + 1) p).hom c = 0)
    (z : ((relativeChainFunctor ℚ).obj P).X 0) :
    ((rightRelativeTensorChains X P).d ((p + 1) + 0) p).hom
      ((rightRelativeTensorFixedLeft X P (p + 1) 0 c).hom z) = 0 := by
  let π := (relativeChainProjection ℚ P).f 0
  letI : Epi π := Cofork.IsColimit.epi (relativeChainProjectionComponentIsCokernelForCap ℚ P 0)
  obtain ⟨v, rfl⟩ := (ModuleCat.epi_iff_surjective π).mp inferInstance z
  dsimp only [π]
  rw [rightRelativeTensorFixedLeft_projection_apply]
  have h := congrArg (fun f => f.hom (tensorChainFixedLeft X P.fst (p + 1) 0 c v))
    ((cokernel.π (rightProductTensorInclusion X P)).comm ((p + 1) + 0) p)
  simp only [ModuleCat.hom_comp, LinearMap.comp_apply] at h
  rw [tensorChainFixedLeft_boundary_zero X P.fst p c hc v, map_zero] at h
  exact h

example (X : TopCat.{0}) (P : TopPair.{0}) (p : ℕ)
    (c : (rationalChains X).X (p + 1))
    (hc : ((rationalChains X).d (p + 1) p).hom c = 0) :
    ((rightRelativeTensorChains X P).d ((p + 1) + 0) p).hom
      ((rightRelativeTensorFixedLeft X P (p + 1) 0 c).hom 0) = 0 := by rw [map_zero, map_zero]

end HodgeLean.Foundations.Motives
