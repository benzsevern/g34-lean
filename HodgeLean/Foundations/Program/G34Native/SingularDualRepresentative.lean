module

public import HodgeLean.Foundations.Program.G34Native.SingularDualCycle

@[expose] public section

/-! # Dual-spoke representatives independent of singular cycle choices -/
set_option maxHeartbeats 400000
set_option backward.isDefEq.respectTransparency false
noncomputable section
open CategoryTheory AlgebraicTopology AlgebraicTopology.Singular
namespace HodgeLean.Foundations.Program.G34Native

variable {T : Type} [TopologicalSpace T]

/-- Replacing a two-cycle by a homologous one preserves its dual-spoke class.
Source: Hatcher, Algebraic Topology, §3.3, cap product on homology. -/
theorem singularDualCycle_class_eq_of_homology_eq
    (φ : Simplicial.Cochain ℤ (TopCat.toSSet.obj (TopCat.of T)) 1)
    (hφ : φ.comp (Simplicial.boundary ℤ 1) = 0)
    (c d : LinearMap.ker ((SingularChainComplex ℤ (TopCat.of T)).sc 2).g.hom)
    (hcd : ((SingularChainComplex ℤ (TopCat.of T)).sc 2).moduleCatHomologyClass c =
      ((SingularChainComplex ℤ (TopCat.of T)).sc 2).moduleCatHomologyClass d) :
    ((SingularChainComplex ℤ (TopCat.of T)).sc 1).moduleCatHomologyClass
        (singularDualCycle φ hφ c) =
      ((SingularChainComplex ℤ (TopCat.of T)).sc 1).moduleCatHomologyClass
        (singularDualCycle φ hφ d) := by
  rw [← capHomologyMap_eq_singularDualCycle, hcd, capHomologyMap_eq_singularDualCycle]

/-- Every specified homology class has a singular representative whose dual
spokes represent its cap class. No cellular decomposition is required.
Source: Hatcher, Algebraic Topology, §3.3, cap and dual cells. -/
theorem singular_cap_dual_representative
    (φ : Simplicial.Cochain ℤ (TopCat.toSSet.obj (TopCat.of T)) 1)
    (hφ : φ.comp (Simplicial.boundary ℤ 1) = 0)
    (w : Homology ℤ (TopCat.of T) 2) :
    ∃ c : LinearMap.ker ((SingularChainComplex ℤ (TopCat.of T)).sc 2).g.hom,
      ((SingularChainComplex ℤ (TopCat.of T)).sc 2).moduleCatHomologyClass c = w ∧
      Simplicial.capHomologyMap ℤ 1 1 φ hφ w =
        ((SingularChainComplex ℤ (TopCat.of T)).sc 1).moduleCatHomologyClass
          (singularDualCycle φ hφ c) := by
  obtain ⟨c, rfl⟩ :=
    ((SingularChainComplex ℤ (TopCat.of T)).sc 2).moduleCatHomologyClass_surjective w
  exact ⟨c, rfl, capHomologyMap_eq_singularDualCycle φ hφ c⟩

end HodgeLean.Foundations.Program.G34Native
