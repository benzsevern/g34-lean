module

public import HodgeLean.Adapters.CycleClassDivisorProduct2Defs
public import HodgeConjecture.Mathlib.Topology.Category.TopPair
public import HodgeConjecture.Lemmas.AlgebraicTopology.Singular.RelativeHomotopyInvariance

@[expose] public section

/-! # Relative support restriction through the small-chain quotient -/
noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicTopology.Singular
namespace HodgeLean.Foundations.Motives
open HodgeLean.Adapters
set_option maxHeartbeats 400000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

/-- Simplices in the second complement are complement-small. -/
def secondComplementSmallSimplicial (Y : TopCat.{0}) (S T : Set Y) :
    TopCat.toSSet.obj (TopCat.of ↥(Tᶜ)) ⟶
      (coverSmallSingularSubcomplex Y (ccm13_complementFamily Y S T) : SSet) :=
  SSet.Subcomplex.lift (TopCat.toSSet.map (topologicalSubsetInclusion Y Tᶜ)) (by
    intro k σ hσ
    obtain ⟨τ, rfl⟩ := hσ
    apply (mem_coverSmallSingularSubcomplex_iff_exists_preimage Y
      (ccm13_complementFamily Y S T) _).mpr
    exact ⟨true, τ, rfl⟩)


/-- The small-simplex lift retains the original ambient inclusion. -/
theorem secondComplementSmallSimplicial_comp (Y : TopCat.{0}) (S T : Set Y) :
    secondComplementSmallSimplicial Y S T ≫
      (coverSmallSingularSubcomplex Y (ccm13_complementFamily Y S T)).ι =
        TopCat.toSSet.map (topologicalSubsetInclusion Y Tᶜ) := by
  unfold secondComplementSmallSimplicial
  exact SSet.Subcomplex.lift_ι _ _

/-- The second-complement chains vanish in the small relative quotient. -/
theorem secondComplement_smallProjection_zero (Y : TopCat.{0}) (S T : Set Y) :
    ((chainPairFunctor ℚ).obj (TopPair.ofSubset Tᶜ)).hom ≫
      ccm14_smallProjection Y S T = 0 := by
  have h : ((chainPairFunctor ℚ).obj (TopPair.ofSubset Tᶜ)).hom =
      SSet.chainComplexMap (secondComplementSmallSimplicial Y S T) (ModuleCat.of ℚ ℚ) ≫
        ccm14_smallInclusion Y S T := by
    change SSet.chainComplexMap _ _ = SSet.chainComplexMap _ _ ≫ SSet.chainComplexMap _ _
    simp only [SSet.chainComplexMap, ← Functor.map_comp]
    exact congrArg (fun f : TopCat.toSSet.obj (TopCat.of ↥(Tᶜ)) ⟶ TopCat.toSSet.obj Y =>
      SSet.chainComplexMap f (ModuleCat.of ℚ ℚ))
      (secondComplementSmallSimplicial_comp Y S T).symm
  rw [h, Category.assoc]
  change _ ≫ (ccm14_smallInclusion Y S T ≫ cokernel.π (ccm14_smallInclusion Y S T)) = 0
  rw [cokernel.condition, comp_zero]

/-- Restriction from one support to its intersection with a second support
already factors through the small relative complex. -/
def relativeSupportSmallLift (Y : TopCat.{0}) (S T : Set Y) :
    (relativeChainFunctor ℚ).obj (TopPair.ofSubset Tᶜ) ⟶
      ccm14_smallRelativeComplex Y S T :=
  cokernel.desc _ (ccm14_smallProjection Y S T) (secondComplement_smallProjection_zero Y S T)

/-- The lift preserves actual ambient-chain representatives. -/
theorem relativeSupportSmallLift_quotient (Y : TopCat.{0}) (S T : Set Y) :
    relativeChainProjection ℚ (TopPair.ofSubset Tᶜ) ≫ relativeSupportSmallLift Y S T =
      ccm14_smallProjection Y S T :=
  cokernel.π_desc _ _ _

/-- Its comparison to genuine relative chains preserves the same original
quotient representative, now modulo the intersection complement. -/
theorem relativeSupportSmallLift_comparison_quotient (Y : TopCat.{0}) (S T : Set Y) :
    relativeChainProjection ℚ (TopPair.ofSubset Tᶜ) ≫
      relativeSupportSmallLift Y S T ≫ ccm14_relativeComparison Y S T =
        relativeChainProjection ℚ (TopPair.ofSubset (S ∩ T)ᶜ) := by
  rw [← Category.assoc, relativeSupportSmallLift_quotient]
  exact cokernel.π_desc _ _ _

/-- The identity comparison of the second-complement and intersection-complement pairs. -/
def supportIntersectionPairMap (Y : TopCat.{0}) (S T : Set Y) :
    TopPair.ofSubset Tᶜ ⟶ TopPair.ofSubset (S ∩ T)ᶜ :=
  TopPair.ofSubsetHom (𝟙 Y) (by
    intro y hy h
    exact hy h.2)

/-- The small-relative lift factors the literal relative chain map of the
identity support comparison. -/
theorem relativeSupportSmallLift_comparison (Y : TopCat.{0}) (S T : Set Y) :
    relativeSupportSmallLift Y S T ≫ ccm14_relativeComparison Y S T =
      (relativeChainFunctor ℚ).map (supportIntersectionPairMap Y S T) := by
  letI : Epi (relativeChainProjection ℚ (TopPair.ofSubset Tᶜ)) := by
    change Epi (cokernel.π _)
    infer_instance
  apply (cancel_epi (relativeChainProjection ℚ (TopPair.ofSubset Tᶜ))).mp
  rw [← Category.assoc, relativeSupportSmallLift_quotient]
  rw [show ccm14_smallProjection Y S T ≫ ccm14_relativeComparison Y S T =
    relativeChainProjection ℚ (TopPair.ofSubset (S ∩ T)ᶜ) from cokernel.π_desc _ _ _]
  have h : relativeChainProjection ℚ (TopPair.ofSubset Tᶜ) ≫
      (relativeChainFunctor ℚ).map (supportIntersectionPairMap Y S T) =
        SSet.chainComplexMap (TopCat.toSSet.map (𝟙 Y)) (ModuleCat.of ℚ ℚ) ≫
          relativeChainProjection ℚ (TopPair.ofSubset (S ∩ T)ᶜ) :=
    TopPair.Homotopy.relativeChainProjection_naturality (R := ℚ)
      (supportIntersectionPairMap Y S T)
  simpa only [SSet.chainComplexMap, CategoryTheory.Functor.map_id,
    NatTrans.id_app, Category.id_comp] using h.symm

end HodgeLean.Foundations.Motives
