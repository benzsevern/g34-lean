module

public import HodgeLean.Foundations.Motives.CorrespondenceRelativeTensorFixedLeft
public import HodgeLean.Foundations.Library.Singular.TensorScalarCocycle

@[expose] public section

/-! # Original relative tensor quotient and actual relative factor chains
-/
noncomputable section
open CategoryTheory Limits
open HodgeLean.Foundations.Singular AlgebraicTopology.Singular
open scoped TensorProduct
namespace HodgeLean.Foundations.Motives
set_option maxHeartbeats 400000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

/-- Tensoring the actual second-factor quotient kills the original subspace
chains in every bidegree of the total tensor complex.
Source: Hatcher, Algebraic Topology, §3.2, relative tensor products. -/
theorem rightProductTensorInclusion_factorProjection_zero (X : TopCat.{0}) (P : TopPair.{0}) :
    rightProductTensorInclusion X P ≫
      HomologicalComplex.tensorHom (𝟙 (rationalChains X)) (relativeChainProjection ℚ P) = 0 := by
  unfold rightProductTensorInclusion rationalTensorChainMap
  rw [show rationalChainMap (𝟙 X) = 𝟙 (rationalChains X) from CategoryTheory.Functor.map_id _ _]
  apply HomologicalComplex.hom_ext
  intro n
  apply HomologicalComplex.mapBifunctor.hom_ext
  intro p q hpq
  change HomologicalComplex.ιTensorObj (rationalChains X) (rationalChains P.snd) p q n hpq ≫
    ((HomologicalComplex.tensorHom (𝟙 (rationalChains X))
      ((chainPairFunctor ℚ).obj P).hom).f n ≫
      (HomologicalComplex.tensorHom (𝟙 (rationalChains X)) (relativeChainProjection ℚ P)).f n) = _
  rw [← Category.assoc, tensorDegreeInclusion_naturality, Category.assoc,
    tensorDegreeInclusion_naturality, ← Category.assoc]
  apply ModuleCat.hom_ext
  apply TensorProduct.ext'
  intro u v
  have hz := congrArg (fun f => (f.f q).hom v)
    (cokernel.condition ((chainPairFunctor ℚ).obj P).hom)
  change ((relativeChainProjection ℚ P).f q).hom
    ((((chainPairFunctor ℚ).obj P).hom.f q).hom v) = 0 at hz
  change (HomologicalComplex.ιTensorObj (rationalChains X)
    ((relativeChainFunctor ℚ).obj P) p q n hpq).hom
      (u ⊗ₜ[ℚ] (((relativeChainProjection ℚ P).f q).hom
        ((((chainPairFunctor ℚ).obj P).hom.f q).hom v))) = 0
  rw [hz, TensorProduct.tmul_zero, map_zero]

/-- The original tensor quotient maps canonically to the tensor of absolute
first-factor chains with the original relative second-factor chains.
Source: Hatcher, Algebraic Topology, §3.2, relative tensor products. -/
def rightRelativeTensorFactorProjection (X : TopCat.{0}) (P : TopPair.{0}) :
    rightRelativeTensorChains X P ⟶
      HomologicalComplex.tensorObj (rationalChains X) ((relativeChainFunctor ℚ).obj P) :=
  cokernel.desc (rightProductTensorInclusion X P)
    (HomologicalComplex.tensorHom (𝟙 (rationalChains X)) (relativeChainProjection ℚ P))
    (rightProductTensorInclusion_factorProjection_zero X P)

/-- The canonical factor projection retains the original tensor quotient map.
Source: Hatcher, Algebraic Topology, §3.2, relative tensor products. -/
theorem rightRelativeTensorFactorProjection_quotient (X : TopCat.{0}) (P : TopPair.{0}) :
    cokernel.π (rightProductTensorInclusion X P) ≫ rightRelativeTensorFactorProjection X P =
      HomologicalComplex.tensorHom (𝟙 (rationalChains X)) (relativeChainProjection ℚ P) :=
  cokernel.π_desc _ _ _

/-- The actual fixed-left relative tensor projects to its original pure tensor
with the actual relative second-factor chain, in the specified bidegree.
Source: Hatcher, Algebraic Topology, §3.2, relative tensor products. -/
theorem rightRelativeTensorFactorProjection_fixedLeft (X : TopCat.{0}) (P : TopPair.{0})
    (p q : ℕ) (c : (rationalChains X).X p) (v : RelativeChainGroup ℚ P q) :
    ((rightRelativeTensorFactorProjection X P).f (p + q)).hom
      ((rightRelativeTensorFixedLeft X P p q c).hom v) =
    (HomologicalComplex.ιTensorObj (rationalChains X) ((relativeChainFunctor ℚ).obj P)
      p q (p + q) rfl).hom (c ⊗ₜ[ℚ] v) := by
  let π := (relativeChainProjection ℚ P).f q
  letI : Epi π := Cofork.IsColimit.epi
    (relativeChainProjectionComponentIsCokernelForCap ℚ P q)
  obtain ⟨w, rfl⟩ := (ModuleCat.epi_iff_surjective π).mp inferInstance v
  dsimp only [π]
  have hq := congrArg (fun f => (f.f (p + q)).hom
    (tensorChainFixedLeft X P.fst p q c w))
    (rightRelativeTensorFactorProjection_quotient X P)
  have hf := congrArg (fun f => f.hom w) (rightRelativeTensorFixedLeft_quotient X P p q c)
  simp only [HomologicalComplex.comp_f, ModuleCat.hom_comp, LinearMap.comp_apply] at hq hf
  rw [hf]
  refine hq.trans ?_
  have hn := congrArg (fun f => f.hom (c ⊗ₜ[ℚ] w))
    (tensorDegreeInclusion_naturality (𝟙 (rationalChains X))
      (relativeChainProjection ℚ P) p q (p + q) rfl)
  exact hn

end HodgeLean.Foundations.Motives
