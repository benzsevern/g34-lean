module

public import HodgeLean.Foundations.Program.PeriodDomainGeometry

@[expose] public section

/-! # Polarization isometry conjugation of nilpotent skew endomorphisms -/
noncomputable section
namespace HodgeLean.Foundations.Program

/-- Conjugation by a bilinear isometry retains nilpotence and polarization
skewness, on the original vector space.
Source: Humphreys, Introduction to Lie Algebras and Representation Theory,
§2.3; Schmid, Invent. Math. 22 (1973), §8, normalization of logarithms. -/
theorem boundary_conjugate_nilpotent_skew
    {K W : Type*} [Field K] [AddCommGroup W] [Module K W]
    (Q : LinearMap.BilinForm K W) (g : W ≃ₗ[K] W)
    (hg : ∀ x y, Q (g x) (g y) = Q x y) (N : Module.End K W)
    (hN : IsNilpotent N) (hskew : ∀ x y, Q (N x) y + Q x (N y) = 0) :
    IsNilpotent (g.toLinearMap * N * g.symm.toLinearMap) ∧
      ∀ x y, Q ((g.toLinearMap * N * g.symm.toLinearMap) x) y +
        Q x ((g.toLinearMap * N * g.symm.toLinearMap) y) = 0 := by
  constructor
  · have heq : g.conjRingEquiv N = g.toLinearMap * N * g.symm.toLinearMap := by
      ext x
      rfl
    rw [← heq]
    exact hN.map g.conjRingEquiv.toRingHom
  · intro x y
    have h₁ := hg (N (g.symm x)) (g.symm y)
    have h₂ := hg (g.symm x) (N (g.symm y))
    simp only [g.apply_symm_apply] at h₁ h₂
    change Q (g (N (g.symm x))) y + Q x (g (N (g.symm y))) = 0
    rw [h₁, h₂]
    exact hskew _ _

#print axioms boundary_conjugate_nilpotent_skew
end HodgeLean.Foundations.Program
