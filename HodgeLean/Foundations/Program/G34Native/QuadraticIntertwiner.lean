module

public import HodgeLean.Foundations.WeilHermitian

@[expose] public section

/-! # Quadratic scalar extension of a rational intertwiner -/
noncomputable section
open HodgeLean.Foundations.WeilHermitian
namespace HodgeLean.Foundations.Program.G34Native
variable {V W : Type*} [AddCommGroup V] [Module ℚ V] [AddCommGroup W] [Module ℚ W]
  {a : ℚ}

/-- A rational equivalence intertwining the specified operators is linear for the resulting
quadratic scalar actions. The original rational map is retained pointwise.
Source: Bourbaki, Algebra, Ch. II, §1, restriction of scalars;
van Geemen, LNM 1594, §5; `equiv_smul`. -/
def quadraticIntertwiner
    (J : {j : Module.End ℚ V // j ∘ₗ j = a • LinearMap.id})
    (L : {j : Module.End ℚ W // j ∘ₗ j = a • LinearMap.id})
    (e : V ≃ₗ[ℚ] W) (he : ∀ x, e (J.1 x) = L.1 (e x)) :
    WithJ V J ≃ₗ[QuadraticAlgebra ℚ a 0] WithJ W L where
  toFun x := (WithJ.equiv L).symm (e (WithJ.equiv J x))
  invFun y := (WithJ.equiv J).symm (e.symm (WithJ.equiv L y))
  left_inv x := by simp only [LinearEquiv.apply_symm_apply, LinearEquiv.symm_apply_apply]
  right_inv y := by simp only [LinearEquiv.apply_symm_apply, LinearEquiv.symm_apply_apply]
  map_add' x y := by simp only [map_add]
  map_smul' z x := by
    apply (WithJ.equiv L).injective
    simp only [LinearEquiv.apply_symm_apply, equiv_smul, map_add, map_smul, he, RingHom.id_apply]

/-- The quadratic-linear map retains exactly the given rational equivalence.
Source: the construction `quadraticIntertwiner`. -/
theorem quadraticIntertwiner_apply
    (J : {j : Module.End ℚ V // j ∘ₗ j = a • LinearMap.id})
    (L : {j : Module.End ℚ W // j ∘ₗ j = a • LinearMap.id})
    (e : V ≃ₗ[ℚ] W) (he : ∀ x, e (J.1 x) = L.1 (e x)) (x : WithJ V J) :
    WithJ.equiv L (quadraticIntertwiner J L e he x) = e (WithJ.equiv J x) := rfl

#print axioms quadraticIntertwiner
#print axioms quadraticIntertwiner_apply
end HodgeLean.Foundations.Program.G34Native
