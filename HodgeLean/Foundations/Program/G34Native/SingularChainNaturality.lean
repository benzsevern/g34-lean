module

public import HodgeLean.Foundations.Program.G34Native.SingularDualLocalCorrection

@[expose] public section

/-! # Chain maps used to localize the dual-spoke correction -/
set_option maxHeartbeats 400000
set_option backward.isDefEq.respectTransparency false
noncomputable section
open CategoryTheory AlgebraicTopology AlgebraicTopology.Singular
namespace HodgeLean.Foundations.Program.G34Native

/-- The actual singular chain maps preserve composition in every degree. -/
theorem singular_chainMap_comp
    {A B C : Type} [TopologicalSpace A] [TopologicalSpace B] [TopologicalSpace C]
    (f : C(A, B)) (g : C(B, C)) (n : ℕ)
    (c : Simplicial.ChainGroup ℤ (TopCat.toSSet.obj (TopCat.of A)) n) :
    hg8_chainMap g n (hg8_chainMap f n c) = hg8_chainMap (g.comp f) n c := by
  let K : TopCat.{0} ⥤ ChainComplex (ModuleCat.{0} ℤ) ℕ :=
    TopCat.toSSet ⋙ (SSet.chainComplexFunctor (ModuleCat.{0} ℤ)).obj (ModuleCat.of ℤ ℤ)
  have h := congrArg (fun u ↦ (u.f n).hom c)
    (K.map_comp (TopCat.ofHom f) (TopCat.ofHom g))
  exact h.symm

/-- The singular chain map commutes with the boundary in the given degrees. -/
theorem singular_chainMap_boundary
    {A B : Type} [TopologicalSpace A] [TopologicalSpace B]
    (f : C(A, B)) (n : ℕ)
    (c : Simplicial.ChainGroup ℤ (TopCat.toSSet.obj (TopCat.of A)) (n + 1)) :
    Simplicial.boundary ℤ n (hg8_chainMap f (n + 1) c) =
      hg8_chainMap f n (Simplicial.boundary ℤ n c) := by
  exact ConcreteCategory.congr_hom
    ((SSet.chainComplexMap (TopCat.toSSet.map (TopCat.ofHom f))
      (ModuleCat.of ℤ ℤ)).comm (n + 1) n) c

end HodgeLean.Foundations.Program.G34Native
