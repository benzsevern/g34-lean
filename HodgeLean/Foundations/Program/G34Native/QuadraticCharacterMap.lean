module

public import HodgeLean.Foundations.WeilHermitian

@[expose] public section

/-! # Quadratic-linear characters from rational characters and their quadratic translates -/
set_option maxHeartbeats 400000
noncomputable section
open HodgeLean.Foundations.WeilHermitian
namespace HodgeLean.Foundations.Program.G34Native
variable {V Λ : Type*} [AddCommGroup V] [Module ℚ V] [AddCommGroup Λ] {a : ℚ}
  (J : {j : Module.End ℚ V // j ∘ₗ j = a • LinearMap.id})
  (f : V →ₗ[ℚ] (Λ →+ ℚ))

/-- The character `f(Ju) + ω f(u)` is linear over the retained quadratic algebra.
Its imaginary coefficient is the original rational character, with coefficient one.
Source: Bourbaki, Algebra, Ch. II, §1, extension of scalars;
van Geemen, LNM 1594, §5, quadratic actions on rational H¹. -/
def quadraticCharacterMap :
    WithJ V J →ₗ[QuadraticAlgebra ℚ a 0] (Λ →+ QuadraticAlgebra ℚ a 0) where
  toFun u :=
    { toFun z := ⟨f (J.1 (WithJ.equiv J u)) z, f (WithJ.equiv J u) z⟩
      map_zero' := by ext <;> exact map_zero _
      map_add' z w := by ext <;> exact map_add _ _ _ }
  map_add' u v := by
    apply AddMonoidHom.ext
    intro z
    change (⟨f (J.1 (WithJ.equiv J (u + v))) z, f (WithJ.equiv J (u + v)) z⟩ :
      QuadraticAlgebra ℚ a 0) =
        ⟨f (J.1 (WithJ.equiv J u)) z, f (WithJ.equiv J u) z⟩ +
          ⟨f (J.1 (WithJ.equiv J v)) z, f (WithJ.equiv J v) z⟩
    apply QuadraticAlgebra.ext <;>
      simp only [map_add, AddMonoidHom.add_apply, QuadraticAlgebra.re_add, QuadraticAlgebra.im_add]
  map_smul' c u := by
    apply AddMonoidHom.ext
    intro z
    change (⟨f (J.1 (WithJ.equiv J (c • u))) z, f (WithJ.equiv J (c • u)) z⟩ :
      QuadraticAlgebra ℚ a 0) = c *
        ⟨f (J.1 (WithJ.equiv J u)) z, f (WithJ.equiv J u) z⟩
    apply QuadraticAlgebra.ext <;>
      simp only [equiv_smul, map_add, map_smul, AddMonoidHom.add_apply,
        AddMonoidHom.smul_apply, apply_apply, smul_eq_mul, RingHom.id_apply,
        QuadraticAlgebra.re_mul, QuadraticAlgebra.im_mul] <;> ring

/-- The imaginary coefficient retains exactly the original rational character.
Source: the definition of `quadraticCharacterMap`. -/
theorem quadraticCharacterMap_im (u : WithJ V J) (z : Λ) :
    (quadraticCharacterMap J f u z).im = f (WithJ.equiv J u) z := rfl

/-- The real coefficient is exactly its translate by the original quadratic generator.
Source: the definition of `quadraticCharacterMap`. -/
theorem quadraticCharacterMap_re (u : WithJ V J) (z : Λ) :
    (quadraticCharacterMap J f u z).re = f (J.1 (WithJ.equiv J u)) z := rfl

/-- No rational character is lost in the quadratic-linear character construction.
Source: the imaginary-coefficient formula `quadraticCharacterMap_im`. -/
theorem quadraticCharacterMap_injective (hf : Function.Injective f) :
    Function.Injective (quadraticCharacterMap J f) := by
  intro u v h
  apply (WithJ.equiv J).injective
  apply hf
  apply AddMonoidHom.ext
  intro z
  exact congrArg (fun χ => (χ z).im) h

/-- Intertwining a rational quadratic action with precomposition puts these characters in
the specified ω-eigenspace. The same operator on the original integral lattice is retained.
Source: van Geemen, LNM 1594, §5; the equation J² = a. -/
theorem quadraticCharacterMap_precomp (j : Λ →+ Λ)
    (hj : ∀ u z, f (J.1 u) z = f u (j z)) (u : WithJ V J) (z : Λ) :
    quadraticCharacterMap J f u (j z) =
      (QuadraticAlgebra.omega : QuadraticAlgebra ℚ a 0) * quadraticCharacterMap J f u z := by
  apply QuadraticAlgebra.ext
  · change f (J.1 (WithJ.equiv J u)) (j z) =
      0 * f (J.1 (WithJ.equiv J u)) z + a * 1 * f (WithJ.equiv J u) z
    rw [← hj, apply_apply, map_smul, AddMonoidHom.smul_apply, smul_eq_mul]
    ring
  · change f (WithJ.equiv J u) (j z) =
      0 * f (WithJ.equiv J u) z + 1 * f (J.1 (WithJ.equiv J u)) z +
        0 * 1 * f (WithJ.equiv J u) z
    rw [← hj]
    ring

#print axioms quadraticCharacterMap
#print axioms quadraticCharacterMap_im
#print axioms quadraticCharacterMap_re
#print axioms quadraticCharacterMap_injective
#print axioms quadraticCharacterMap_precomp
end HodgeLean.Foundations.Program.G34Native
