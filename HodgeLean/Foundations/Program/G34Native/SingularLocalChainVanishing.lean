module

public import HodgeLean.Foundations.Program.PrymParabolicIntersectionPermutation
public import HodgeLean.Foundations.Program.HurwitzFamilyMarkedB62cSupportNeighborhood

@[expose] public section

/-! # Vanishing near a point for specified singular two-chains -/
set_option maxHeartbeats 400000
set_option backward.isDefEq.respectTransparency false
noncomputable section
open CategoryTheory AlgebraicTopology AlgebraicTopology.Singular
namespace HodgeLean.Foundations.Program.G34Native

/-- If a specified two-chain has zero local class at a point, the same is
true nearby wherever its relative projection is a cycle.
Source: Hatcher, Algebraic Topology, §3.3, local homology and excision. -/
theorem singular_two_chain_class_zero_near_point
    {X : Type} [TopologicalSpace X] [T2Space X]
    (a : Simplicial.ChainGroup ℤ (TopCat.toSSet.obj (TopCat.of X)) 2)
    (x : X)
    (hc : (((relativeChainFunctor ℤ).obj (pointComplementPair x)).sc 2).g.hom
      (((relativeChainProjection ℤ (pointComplementPair x)).f 2).hom a) = 0)
    (hx : (((relativeChainFunctor ℤ).obj (pointComplementPair x)).sc 2).moduleCatHomologyClass
        ⟨((relativeChainProjection ℤ (pointComplementPair x)).f 2).hom a, hc⟩ = 0) :
    ∃ W : Set X, IsOpen W ∧ x ∈ W ∧ ∀ y ∈ W,
      ∀ hcy : (((relativeChainFunctor ℤ).obj (pointComplementPair y)).sc 2).g.hom
          (((relativeChainProjection ℤ (pointComplementPair y)).f 2).hom a) = 0,
      (((relativeChainFunctor ℤ).obj (pointComplementPair y)).sc 2).moduleCatHomologyClass
          ⟨((relativeChainProjection ℤ (pointComplementPair y)).f 2).hom a, hcy⟩ = 0 := by
  obtain ⟨v, u, hu⟩ := hga_chain_boundary_mod_subspace (pointComplementPair x) a hc hx
  obtain ⟨W, hW, hxW, hmem⟩ := b6m_chain_complement_neighborhood ℤ {x} 2 u
  refine ⟨W, hW, hxW (Set.mem_singleton x), ?_⟩
  intro y hy hcy
  obtain ⟨u', hu'⟩ := hmem {y} (Set.singleton_subset_iff.mpr hy)
  apply hga_relative_class_zero_of_boundary_mod_subspace (pointComplementPair y)
    a hcy v u'
  exact hu.trans (congrArg (fun z ↦ ((SingularChainComplex ℤ (TopCat.of X)).d 3 2).hom v + z)
    hu'.symm)

end HodgeLean.Foundations.Program.G34Native
