module

public import HodgeLean.Foundations.Library.BaseChange.ChartKernel

@[expose] public section

/-! # Naturality of the original canonical kernel comparison -/
noncomputable section
open scoped TensorProduct
namespace TwoChartCech
universe u v w

/-- The original tensor-to-kernel comparison commutes with every commuting
square of differentials. This applies in particular to chain maps.
Source: Hartshorne, Algebraic Geometry, III.12.7–12.11, natural cohomology comparison. -/
theorem kerBaseChangeHom_natural
    {R : Type u} [CommRing R]
    {P Q P' Q' : Type v}
    [AddCommGroup P] [Module R P] [AddCommGroup Q] [Module R Q]
    [AddCommGroup P'] [Module R P'] [AddCommGroup Q'] [Module R Q']
    (d : P →ₗ[R] Q) (d' : P' →ₗ[R] Q')
    (a : P →ₗ[R] P') (b : Q →ₗ[R] Q') (h : d'.comp a = b.comp d)
    (A : Type w) [CommRing A] [Algebra R A] :
    (kerBaseChangeHom d' A).comp ((kerMap d d' a b h).baseChange A) =
      (kerMap (d.baseChange A) (d'.baseChange A) (a.baseChange A) (b.baseChange A)
        (by rw [← LinearMap.baseChange_comp, h, LinearMap.baseChange_comp])).comp
          (kerBaseChangeHom d A) := by
  ext x
  change ((LinearMap.ker d').subtype.baseChange A)
      ((kerMap d d' a b h).baseChange A (1 ⊗ₜ[R] x)) =
    a.baseChange A (((LinearMap.ker d).subtype.baseChange A) (1 ⊗ₜ[R] x))
  simp only [LinearMap.baseChange_tmul]
  rfl

/-- A universal kernel comparison transports canonical base change along its
original commuting square.
Source: Hartshorne, Algebraic Geometry, III.12.7–12.11, natural cohomology comparison. -/
theorem kerBaseChangeHom_bijective_of_comparison
    {R A : Type u} [CommRing R] [CommRing A] [Algebra R A]
    {P Q P' Q' : Type v}
    [AddCommGroup P] [Module R P] [AddCommGroup Q] [Module R Q]
    [AddCommGroup P'] [Module R P'] [AddCommGroup Q'] [Module R Q']
    (d : P →ₗ[R] Q) (d' : P' →ₗ[R] Q')
    (a : P →ₗ[R] P') (b : Q →ₗ[R] Q') (h : d'.comp a = b.comp d)
    (hk : Function.Bijective (kerMap d d' a b h))
    (hkA : Function.Bijective
      (kerMap (d.baseChange A) (d'.baseChange A) (a.baseChange A) (b.baseChange A)
        (by rw [← LinearMap.baseChange_comp, h, LinearMap.baseChange_comp])))
    (hd : Function.Bijective (kerBaseChangeHom d A)) :
    Function.Bijective (kerBaseChangeHom d' A) := by
  let E := LinearEquiv.ofBijective (kerMap d d' a b h) hk
  have hb : Function.Bijective ((kerMap d d' a b h).baseChange A) := by
    change Function.Bijective (E.baseChange R A _ _).toLinearMap
    exact (E.baseChange R A _ _).bijective
  have hc := hkA.comp hd
  rw [← LinearMap.coe_comp, ← kerBaseChangeHom_natural d d' a b h A] at hc
  constructor
  · intro x y hxy
    obtain ⟨x₀, rfl⟩ := hb.surjective x
    obtain ⟨y₀, rfl⟩ := hb.surjective y
    exact congrArg _ (hc.injective hxy)
  · intro y
    obtain ⟨x, hx⟩ := hc.surjective y
    exact ⟨_, hx⟩

#print axioms kerBaseChangeHom_bijective_of_comparison
#print axioms kerBaseChangeHom_natural
end TwoChartCech
