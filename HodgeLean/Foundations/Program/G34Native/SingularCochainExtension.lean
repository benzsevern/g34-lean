module

public import HodgeLean.Foundations.Program.G34Native.SingularDualChain
public import HodgeLean.Foundations.Program.HurwitzFamilyMarkedB62cChains
public import HodgeLean.Foundations.Program.PrymParabolicSkeletaCells

@[expose] public section

/-! # Extension of integral singular cochains from an embedded subspace -/
set_option maxHeartbeats 400000
set_option backward.isDefEq.respectTransparency false
noncomputable section
open CategoryTheory AlgebraicTopology AlgebraicTopology.Singular
namespace HodgeLean.Foundations.Program.G34Native

/-- A singular cochain on an injectively mapped space extends to the ambient
space, in every degree. Continuity is required of the space map, not the cochain.
Source: Hatcher, Algebraic Topology, §3.1, singular cochains on free chain groups. -/
theorem singular_cochain_extension
    {A B : Type} [TopologicalSpace A] [TopologicalSpace B]
    (f : C(A, B)) (hf : Function.Injective f) (n : ℕ)
    (η : Simplicial.Cochain ℤ (TopCat.toSSet.obj (TopCat.of A)) n) :
    ∃ ξ : Simplicial.Cochain ℤ (TopCat.toSSet.obj (TopCat.of B)) n,
      ξ.comp (hg8_chainMap f n) = η := by
  let F := TopCat.toSSet.map (TopCat.ofHom f)
  let i := F.app (Opposite.op (SimplexCategory.mk n))
  have hi : Function.Injective i :=
    hg8_toSSet_injective (TopCat.ofHom f) hf _
  let g := fun σ ↦ η (Simplicial.chainOfSimplex ℤ σ)
  let e := Function.extend i g (fun _ ↦ (0 : ℤ))
  refine ⟨singularChainLift n e, ?_⟩
  apply b6m_chainMap_ext _ n ℤ
  intro σ
  change singularChainLift n e (hg8_chainMap f n (Simplicial.chainOfSimplex ℤ σ)) = _
  rw [Simplicial.chainOfSimplex_map ℤ F σ, singularChainLift_simplex]
  exact hi.extend_apply g (fun _ ↦ (0 : ℤ)) σ

end HodgeLean.Foundations.Program.G34Native
