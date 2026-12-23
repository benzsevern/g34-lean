module

public import HodgeLean.Foundations.Program.G34Native.SingularDualChain

@[expose] public section

/-! # Linear extensionality retaining the specified integer module structure -/
set_option maxHeartbeats 400000
set_option backward.isDefEq.respectTransparency false
noncomputable section
open CategoryTheory AlgebraicTopology
namespace HodgeLean.Foundations.Program.G34Native

/-- Maps from singular chains agree when their values on simplices agree.
The codomain retains its specified integer module structure. -/
theorem singular_chain_linear_ext
    {T : Type} [TopologicalSpace T] (n : ℕ)
    {M : Type} [AddCommGroup M] [Module ℤ M]
    (f g : Simplicial.ChainGroup ℤ (TopCat.toSSet.obj (TopCat.of T)) n →ₗ[ℤ] M)
    (h : ∀ σ, f (Simplicial.chainOfSimplex ℤ σ) =
      g (Simplicial.chainOfSimplex ℤ σ)) : f = g := by
  suffices he : ModuleCat.ofHom f = ModuleCat.ofHom g from congrArg ModuleCat.Hom.hom he
  apply SSet.chainComplex_hom_ext
  intro σ
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro a
  change ℤ at a
  have hi : ((TopCat.toSSet.obj (TopCat.of T)).ιChainComplex
      (R := ModuleCat.of ℤ ℤ) σ).hom a = a • Simplicial.chainOfSimplex ℤ σ := by
    rw [Simplicial.chainOfSimplex, ← map_zsmul]
    simp
  change f (((TopCat.toSSet.obj (TopCat.of T)).ιChainComplex
      (R := ModuleCat.of ℤ ℤ) σ).hom a) =
    g (((TopCat.toSSet.obj (TopCat.of T)).ιChainComplex
      (R := ModuleCat.of ℤ ℤ) σ).hom a)
  rw [hi, map_zsmul, map_zsmul, h]

end HodgeLean.Foundations.Program.G34Native
