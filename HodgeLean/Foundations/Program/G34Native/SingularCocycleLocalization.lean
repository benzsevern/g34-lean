module

public import HodgeLean.Foundations.Program.G34Native.SingularCochainExtension
public import HodgeLean.Foundations.Program.G34Native.SingularChainNaturality

@[expose] public section

/-! # A relative cocycle representative from a primitive on a subspace -/
set_option maxHeartbeats 400000
set_option backward.isDefEq.respectTransparency false
noncomputable section
open CategoryTheory AlgebraicTopology AlgebraicTopology.Singular
namespace HodgeLean.Foundations.Program.G34Native

/-- A cocycle whose restriction has a specified primitive has a cohomologous
representative vanishing on every chain from that subspace.
Source: Hatcher, Algebraic Topology, §3.1, relative cohomology exact sequence. -/
theorem singular_cocycle_localization
    {A B : Type} [TopologicalSpace A] [TopologicalSpace B]
    (f : C(A, B)) (hf : Function.Injective f)
    (φ : Simplicial.Cochain ℤ (TopCat.toSSet.obj (TopCat.of B)) 1)
    (hφ : φ.comp (Simplicial.boundary ℤ 1) = 0)
    (η : Simplicial.Cochain ℤ (TopCat.toSSet.obj (TopCat.of A)) 0)
    (hη : φ.comp (hg8_chainMap f 1) = Simplicial.coboundary ℤ 0 η) :
    ∃ (ψ : Simplicial.Cochain ℤ (TopCat.toSSet.obj (TopCat.of B)) 1)
      (ξ : Simplicial.Cochain ℤ (TopCat.toSSet.obj (TopCat.of B)) 0),
      φ - ψ = Simplicial.coboundary ℤ 0 ξ ∧
      ψ.comp (Simplicial.boundary ℤ 1) = 0 ∧
      ψ.comp (hg8_chainMap f 1) = 0 := by
  obtain ⟨ξ, hξ⟩ := singular_cochain_extension f hf 0 η
  let ψ := φ - Simplicial.coboundary ℤ 0 ξ
  refine ⟨ψ, ξ, ?_, ?_, ?_⟩
  · dsimp only [ψ]
    abel
  · change (φ - Simplicial.coboundary ℤ 0 ξ).comp (Simplicial.boundary ℤ 1) = 0
    rw [LinearMap.sub_comp, hφ]
    change 0 - Simplicial.coboundary ℤ 1 (Simplicial.coboundary ℤ 0 ξ) = 0
    rw [Simplicial.coboundary_coboundary, sub_self]
  · have hd : (Simplicial.coboundary ℤ 0 ξ).comp (hg8_chainMap f 1) =
        Simplicial.coboundary ℤ 0 η := by
      ext c
      change ξ (Simplicial.boundary ℤ 0 (hg8_chainMap f 1 c)) =
        η (Simplicial.boundary ℤ 0 c)
      rw [singular_chainMap_boundary]
      exact LinearMap.congr_fun hξ _
    change (φ - Simplicial.coboundary ℤ 0 ξ).comp (hg8_chainMap f 1) = 0
    rw [LinearMap.sub_comp, hη, hd, sub_self]

end HodgeLean.Foundations.Program.G34Native
