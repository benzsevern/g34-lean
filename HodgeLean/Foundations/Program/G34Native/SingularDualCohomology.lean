module

public import HodgeLean.Foundations.Program.G34Native.SingularDualRepresentative

@[expose] public section

/-! # Changing the cocycle representative in the dual-spoke comparison -/
set_option maxHeartbeats 400000
set_option backward.isDefEq.respectTransparency false
noncomputable section
open CategoryTheory AlgebraicTopology AlgebraicTopology.Singular
namespace HodgeLean.Foundations.Program.G34Native

variable {T : Type} [TopologicalSpace T]

/-- Cochains differing by a coboundary agree on every integral one-cycle. -/
theorem cochain_eval_eq_of_sub_eq_coboundary
    (φ ψ : Simplicial.Cochain ℤ (TopCat.toSSet.obj (TopCat.of T)) 1)
    (η : Simplicial.Cochain ℤ (TopCat.toSSet.obj (TopCat.of T)) 0)
    (h : φ - ψ = Simplicial.coboundary ℤ 0 η)
    (z : LinearMap.ker ((SingularChainComplex ℤ (TopCat.of T)).sc 1).g.hom) :
    φ z.1 = ψ z.1 := by
  have hz := z.2
  change ((SingularChainComplex ℤ (TopCat.of T)).d 1
    ((ComplexShape.down ℕ).next 1)).hom z.1 = 0 at hz
  rw [ChainComplex.next_nat_succ 0] at hz
  have he := LinearMap.congr_fun h z.1
  change φ z.1 - ψ z.1 = η (Simplicial.boundary ℤ 0 z.1) at he
  rw [show Simplicial.boundary ℤ 0 z.1 = 0 from hz, map_zero] at he
  exact sub_eq_zero.mp he

/-- Changing a cocycle by a coboundary preserves the actual dual-spoke class.
Source: Hatcher, Algebraic Topology, §3.3, cap product on cohomology. -/
theorem singularDualCycle_class_eq_of_sub_eq_coboundary
    (φ ψ : Simplicial.Cochain ℤ (TopCat.toSSet.obj (TopCat.of T)) 1)
    (hφ : φ.comp (Simplicial.boundary ℤ 1) = 0)
    (hψ : ψ.comp (Simplicial.boundary ℤ 1) = 0)
    (η : Simplicial.Cochain ℤ (TopCat.toSSet.obj (TopCat.of T)) 0)
    (h : φ - ψ = Simplicial.coboundary ℤ 0 η)
    (c : LinearMap.ker ((SingularChainComplex ℤ (TopCat.of T)).sc 2).g.hom) :
    ((SingularChainComplex ℤ (TopCat.of T)).sc 1).moduleCatHomologyClass
        (singularDualCycle φ hφ c) =
      ((SingularChainComplex ℤ (TopCat.of T)).sc 1).moduleCatHomologyClass
        (singularDualCycle ψ hψ c) := by
  rw [← capHomologyMap_eq_singularDualCycle, ← capHomologyMap_eq_singularDualCycle]
  have he := Simplicial.capCocycleHomologyLinear_eq_of_sub_eq_coboundary ℤ 0 1
    ⟨φ, hφ⟩ ⟨ψ, hψ⟩ η h
  exact LinearMap.congr_fun he
    (((SingularChainComplex ℤ (TopCat.of T)).sc 2).moduleCatHomologyClass c)

end HodgeLean.Foundations.Program.G34Native
