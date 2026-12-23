module

public import HodgeLean.Foundations.Program.G34Native.SingularSquareSupport
public import HodgeLean.Foundations.Program.HurwitzFamilyMarkedB62cSupportNeighborhood

@[expose] public section

/-! # Restricting specified relative cycles to smaller supports -/
set_option maxHeartbeats 400000
set_option backward.isDefEq.respectTransparency false
noncomputable section
open CategoryTheory AlgebraicTopology AlgebraicTopology.Singular
namespace HodgeLean.Foundations.Program.G34Native

/-- Support restriction retains the specified ambient two-chain.
Source: Hatcher, Algebraic Topology, §2.1, naturality of relative homology. -/
theorem relative_two_chain_class_support_map
    {X : Type} [TopologicalSpace X] (A B : Set X) (hBA : B ⊆ A)
    (a : Simplicial.ChainGroup ℤ (TopCat.toSSet.obj (TopCat.of X)) 2)
    (hcA : (((relativeChainFunctor ℤ).obj
        (TopPair.ofSubset (X := TopCat.of X) Aᶜ)).sc 2).g.hom
      (((relativeChainProjection ℤ (TopPair.ofSubset (X := TopCat.of X) Aᶜ)).f 2).hom a) = 0)
    (hcB : (((relativeChainFunctor ℤ).obj
        (TopPair.ofSubset (X := TopCat.of X) Bᶜ)).sc 2).g.hom
      (((relativeChainProjection ℤ (TopPair.ofSubset (X := TopCat.of X) Bᶜ)).f 2).hom a) = 0) :
    relativeHomologyMap ℤ 2 (supportInclusionPairMap (TopCat.of X) hBA)
      ((((relativeChainFunctor ℤ).obj (TopPair.ofSubset (X := TopCat.of X) Aᶜ)).sc 2).moduleCatHomologyClass
          ⟨((relativeChainProjection ℤ (TopPair.ofSubset (X := TopCat.of X) Aᶜ)).f 2).hom a,
            hcA⟩) =
      (((relativeChainFunctor ℤ).obj (TopPair.ofSubset (X := TopCat.of X) Bᶜ)).sc 2).moduleCatHomologyClass
          ⟨((relativeChainProjection ℤ (TopPair.ofSubset (X := TopCat.of X) Bᶜ)).f 2).hom a,
            hcB⟩ := by
  let P := TopPair.ofSubset (X := TopCat.of X) Aᶜ
  let Q := TopPair.ofSubset (X := TopCat.of X) Bᶜ
  let f := supportInclusionPairMap (TopCat.of X) hBA
  let F := (HomologicalComplex.shortComplexFunctor (ModuleCat ℤ) (.down ℕ) 2).map
    ((relativeChainFunctor ℤ).map f)
  have hnat := TopPair.Homotopy.relativeChainProjection_naturality (R := ℤ) f
  change relativeChainProjection ℤ P ≫ (relativeChainFunctor ℤ).map f =
    ((singularChainComplexFunctor (ModuleCat.{0} ℤ)).obj (ModuleCat.of ℤ ℤ)).map
      (𝟙 (TopCat.of X)) ≫ relativeChainProjection ℤ Q at hnat
  rw [CategoryTheory.Functor.map_id, Category.id_comp] at hnat
  have hn := ShortComplex.moduleCatHomologyClass_naturality F
    (⟨((relativeChainProjection ℤ P).f 2).hom a, hcA⟩ :
      LinearMap.ker (((relativeChainFunctor ℤ).obj P).sc 2).g.hom)
  change relativeHomologyMap ℤ 2 f _ = _ at hn
  refine hn.trans ?_
  apply congrArg (((relativeChainFunctor ℤ).obj Q).sc 2).moduleCatHomologyClass
  apply Subtype.ext
  exact congrArg (fun m ↦ (m.f 2).hom a) hnat

end HodgeLean.Foundations.Program.G34Native
