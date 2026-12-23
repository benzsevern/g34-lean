module

public import HodgeLean.Foundations.WeilHermitian

@[expose] public section

/-! # Reconstructing a Weil pairing similarity from its rational coefficient -/
noncomputable section
open HodgeLean.Foundations.WeilHermitian
namespace HodgeLean.Foundations.Program.G34Native

/-- The imaginary coefficient determines a quadratic sesquilinear similarity
of the Weil form. Linearity in the second argument supplies its real coefficient.
Source: van Geemen, An introduction to the Hodge conjecture for abelian
varieties, LNM 1594, §5; the normalization of `weilHermitian`. -/
theorem weilHermitian_similarity_of_im
    {V W : Type*} [AddCommGroup V] [Module ℚ V] {a : ℚ}
    (J : {j : Module.End ℚ V // j ∘ₗ j = a • LinearMap.id})
    [AddCommGroup W] [Module (QuadraticAlgebra ℚ a 0) W]
    (E : LinearMap.BilinForm ℚ V)
    (hskew : ∀ x y, E (J.1 x) y = -E x (J.1 y))
    (S : W →ₗ⋆[QuadraticAlgebra ℚ a 0] W →ₗ[QuadraticAlgebra ℚ a 0]
      QuadraticAlgebra ℚ a 0)
    (e : WithJ V J →ₗ[QuadraticAlgebra ℚ a 0] W) (c : ℚ)
    (hE : ∀ x y : WithJ V J,
      E (WithJ.equiv J x) (WithJ.equiv J y) = c * (S (e x) (e y)).im)
    (x y : WithJ V J) :
    weilHermitian E J hskew x y =
      algebraMap ℚ (QuadraticAlgebra ℚ a 0) c * S (e x) (e y) := by
  apply QuadraticAlgebra.ext
  · change E (WithJ.equiv J x) (J.1 (WithJ.equiv J y)) = _
    have h := hE x ((QuadraticAlgebra.omega : QuadraticAlgebra ℚ a 0) • y)
    rw [equiv_omega_smul, map_smul, map_smul, smul_eq_mul] at h
    simpa only [QuadraticAlgebra.im_mul, QuadraticAlgebra.omega,
      zero_mul, one_mul,
      zero_add, add_zero, QuadraticAlgebra.re_mul, QuadraticAlgebra.algebraMap_re,
      QuadraticAlgebra.algebraMap_im, mul_zero] using h
  · simpa only [im_weilHermitian, QuadraticAlgebra.im_mul,
      QuadraticAlgebra.algebraMap_re, QuadraticAlgebra.algebraMap_im,
      zero_mul, add_zero] using hE x y

/-- Multiplication of a quadratic cup pairing by omega turns its real coefficient
into the imaginary coefficient of the Weil form, with the same rational scale.
Source: van Geemen, LNM 1594, §5; the normalization of `weilHermitian`. -/
theorem weilHermitian_similarity_of_re
    {V W : Type*} [AddCommGroup V] [Module ℚ V] {a : ℚ}
    (J : {j : Module.End ℚ V // j ∘ₗ j = a • LinearMap.id})
    [AddCommGroup W] [Module (QuadraticAlgebra ℚ a 0) W]
    (E : LinearMap.BilinForm ℚ V)
    (hskew : ∀ x y, E (J.1 x) y = -E x (J.1 y))
    (S : W →ₗ⋆[QuadraticAlgebra ℚ a 0] W →ₗ[QuadraticAlgebra ℚ a 0]
      QuadraticAlgebra ℚ a 0)
    (e : WithJ V J →ₗ[QuadraticAlgebra ℚ a 0] W) (c : ℚ)
    (hE : ∀ x y : WithJ V J,
      E (WithJ.equiv J x) (WithJ.equiv J y) = c * (S (e x) (e y)).re)
    (x y : WithJ V J) :
    weilHermitian E J hskew x y =
      algebraMap ℚ (QuadraticAlgebra ℚ a 0) c *
        ((QuadraticAlgebra.omega : QuadraticAlgebra ℚ a 0) * S (e x) (e y)) := by
  apply weilHermitian_similarity_of_im J E hskew
    ((QuadraticAlgebra.omega : QuadraticAlgebra ℚ a 0) • S) e c ?_ x y
  intro u v
  simpa only [LinearMap.smul_apply, smul_eq_mul, QuadraticAlgebra.im_mul,
    QuadraticAlgebra.omega, zero_mul, one_mul, zero_add, add_zero] using hE u v

#print axioms weilHermitian_similarity_of_re
#print axioms weilHermitian_similarity_of_im
end HodgeLean.Foundations.Program.G34Native
