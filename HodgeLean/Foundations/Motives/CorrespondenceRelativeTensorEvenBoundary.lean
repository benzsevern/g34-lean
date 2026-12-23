module

public import HodgeLean.Foundations.Motives.CorrespondenceRelativeTensorProjection
public import HodgeLean.Foundations.Motives.CorrespondenceFixedLeftTensorEvenBoundary
public import HodgeLean.Foundations.Port.AlgebraicTopology.Singular.Cap.Relative

@[expose] public section

/-! # Original boundaries on actual fixed-left relative tensor chains
-/
noncomputable section
open CategoryTheory Limits AlgebraicTopology.Singular
open HodgeLean.Foundations.Singular
namespace HodgeLean.Foundations.Motives
set_option maxHeartbeats 400000
set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

/-- Tensoring an original positive even-degree cycle with relative chains
commutes with the original differentials in the actual tensor quotient.
Source: Hatcher, Algebraic Topology, §3.2, boundary of cross products. -/
theorem rightRelativeTensorFixedLeft_boundary_even (X : TopCat.{0}) (P : TopPair.{0})
    (d q : ℕ) (hd : Even d) (hpos : 0 < d) (c : (rationalChains X).X d)
    (hc : ((rationalChains X).d d (d - 1)).hom c = 0) :
    ((rightRelativeTensorChains X P).d (d + (q + 1)) (d + q)).hom.comp
        (rightRelativeTensorFixedLeft X P d (q + 1) c).hom =
      (rightRelativeTensorFixedLeft X P d q c).hom.comp (relativeBoundary ℚ P q) := by
  ext z
  let π := (relativeChainProjection ℚ P).f (q + 1)
  letI : Epi π := Cofork.IsColimit.epi
    (relativeChainProjectionComponentIsCokernelForCap ℚ P (q + 1))
  obtain ⟨v, rfl⟩ := (ModuleCat.epi_iff_surjective π).mp inferInstance z
  dsimp only [π]
  simp only [LinearMap.comp_apply]
  rw [rightRelativeTensorFixedLeft_projection_apply,
    relativeBoundary_projection ℚ P q v, rightRelativeTensorFixedLeft_projection_apply]
  have h := congrArg (fun k => k.hom (tensorChainFixedLeft X P.fst d (q + 1) c v))
    ((cokernel.π (rightProductTensorInclusion X P)).comm (d + (q + 1)) (d + q))
  simp only [ModuleCat.hom_comp, LinearMap.comp_apply] at h
  rw [tensorChainFixedLeft_boundary_even X P.fst d q hd hpos c hc v] at h
  exact h

end HodgeLean.Foundations.Motives
