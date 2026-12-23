module

public import HodgeConjecture.Lemmas.Algebra.Homology.LinearDualNaturality
public import HodgeLean.Foundations.Motives.CorrespondencePDPort.Foundations.RationalHomologyManifold.RelativeChainKernel

@[expose] public section

/-! # Actual cycle representatives on a subspace
-/
noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicTopology.Singular
open HodgeLean.Foundations.RationalHomologyManifold
namespace HodgeLean.Foundations.Motives
set_option maxHeartbeats 200000
set_option maxRecDepth 4000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

/-- An actual ambient cycle with zero relative chain projection has an actual
subspace cycle representative, with its boundary equation retained.
Source: Hatcher, Algebraic Topology, §2.1, relative singular chains. -/
theorem supported_cycle_lift (P : TopPair.{0}) (n : ℕ)
    (z : LinearMap.ker (((((chainPairFunctor ℚ).obj P).right).sc n).g.hom))
    (hz : (relativeChainProjection ℚ P).f n z.1 = 0) :
    ∃ y : LinearMap.ker (((((chainPairFunctor ℚ).obj P).left).sc n).g.hom),
      ((chainPairFunctor ℚ).obj P).hom.f n y.1 = z.1 := by
  let f := ((chainPairFunctor ℚ).obj P).hom
  obtain ⟨y, hy⟩ := (relativeChainProjection_zero_iff P n z.1).mp hz
  refine ⟨⟨y, ?_⟩, hy⟩
  let k := (ComplexShape.down ℕ).next n
  letI : IsSplitMono (f.f k) := relativeChainMap_isSplitMono ℚ P k
  apply (ModuleCat.mono_iff_injective (f.f k)).mp inferInstance
  rw [map_zero]
  change (f.f k) ((((chainPairFunctor ℚ).obj P).left).d n k y) = 0
  rw [← ConcreteCategory.comp_apply, ← f.comm n k, ConcreteCategory.comp_apply, hy]
  exact z.property


/-- A rational cycle supported on a subspace represents an ambient homology
class in the image of the actual subspace inclusion.
Source: Hatcher, Algebraic Topology, §2.1, relative singular chains. -/
theorem supported_homology_class_lift (P : TopPair.{0}) (n : ℕ)
    (z : LinearMap.ker (((((chainPairFunctor ℚ).obj P).right).sc n).g.hom))
    (hz : (relativeChainProjection ℚ P).f n z.1 = 0) :
    ∃ y : (((chainPairFunctor ℚ).obj P).left).homology n,
      HomologicalComplex.homologyMap ((chainPairFunctor ℚ).obj P).hom n y =
        ((((chainPairFunctor ℚ).obj P).right).sc n).moduleCatHomologyClass z := by
  obtain ⟨y, hy⟩ := supported_cycle_lift P n z hz
  refine ⟨(((((chainPairFunctor ℚ).obj P).left).sc n).moduleCatHomologyClass y), ?_⟩
  change (ShortComplex.homologyMap
    ((HomologicalComplex.shortComplexFunctor (ModuleCat ℚ) (ComplexShape.down ℕ) n).map
      ((chainPairFunctor ℚ).obj P).hom)).hom
    (((((chainPairFunctor ℚ).obj P).left).sc n).moduleCatHomologyClass y) = _
  rw [ShortComplex.moduleCatHomologyClass_naturality]
  congr 1
  apply Subtype.ext
  exact hy

#print axioms supported_cycle_lift
#print axioms supported_homology_class_lift
end HodgeLean.Foundations.Motives
