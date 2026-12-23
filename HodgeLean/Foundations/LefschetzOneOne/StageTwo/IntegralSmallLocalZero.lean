module

public import HodgeLean.Foundations.LefschetzOneOne.StageTwo.IntegralSmallMembers

@[expose] public section

/-! Local vanishing detects vanishing on small integral chains. -/
noncomputable section
set_option maxHeartbeats 200000
set_option backward.isDefEq.respectTransparency false
open CategoryTheory AlgebraicTopology.Singular Opposite
open scoped Simplicial
namespace HodgeLean.Foundations.LefschetzOneOne.StageTwo.IntegralSingular

/-- Vanishing on every member of a family implies vanishing on all subordinate integral chains.
Source: Hatcher, Algebraic Topology, Proposition 2.21 and §3.1. -/
theorem smallRestriction_zero_of_member_zero {ι : Type} (X : TopCat.{0})
    (U : ι → Set X) (n : ℕ)
    (φ : Module.Dual ℤ (((TopCat.toSSet.obj X).chainComplex (ModuleCat.of ℤ ℤ)).X n))
    (hφ : ∀ i, (HomologicalComplex.linearDualMap
      (SSet.chainComplexMap (TopCat.toSSet.map (topologicalSubsetInclusion X (U i)))
        (ModuleCat.of ℤ ℤ))).f n φ = 0) :
    (smallCochainRestriction X U).f n φ = 0 := by
  apply_fun ModuleCat.ofHom
  · apply SSet.chainComplex_hom_ext
    intro x
    obtain ⟨i, y, hy⟩ :=
      (mem_coverSmallSingularSubcomplex_iff_exists_preimage X U x.val).mp x.property
    let g := TopCat.toSSet.map (topologicalSubsetInclusion X (U i))
    have hg : (SSet.chainComplexMap g (ModuleCat.of ℤ ℤ)).f n ≫ ModuleCat.ofHom φ = 0 :=
      ModuleCat.hom_ext (hφ i)
    change (coverSmallSingularSubcomplex X U : SSet).ιChainComplex x ≫
      (SSet.chainComplexMap (coverSmallSingularSubcomplex X U).ι (ModuleCat.of ℤ ℤ)).f n ≫
        ModuleCat.ofHom φ = 0
    calc
      _ = (TopCat.toSSet.obj X).ιChainComplex x.val ≫ ModuleCat.ofHom φ := by
        rw [← Category.assoc, SSet.ι_chainComplexMap_f]
        rfl
      _ = (TopCat.toSSet.obj X).ιChainComplex (g.app _ y) ≫ ModuleCat.ofHom φ := by rw [hy]
      _ = (TopCat.toSSet.obj (TopCat.of (U i))).ιChainComplex y ≫
          (SSet.chainComplexMap g (ModuleCat.of ℤ ℤ)).f n ≫ ModuleCat.ofHom φ := by
        rw [← Category.assoc, SSet.ι_chainComplexMap_f]
      _ = 0 := by rw [hg, Limits.comp_zero]
  · intro f g h
    exact congrArg ModuleCat.Hom.hom h

#print axioms smallRestriction_zero_of_member_zero
end HodgeLean.Foundations.LefschetzOneOne.StageTwo.IntegralSingular
