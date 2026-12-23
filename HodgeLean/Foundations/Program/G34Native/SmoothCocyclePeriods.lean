module

public import HodgeLean.Foundations.Program.HurwitzFamilyMarkedB62cRational

@[expose] public section

/-! # Integral functionals and the kernel of the period marking -/

set_option maxHeartbeats 400000
set_option backward.isDefEq.respectTransparency false
noncomputable section
open CategoryTheory AlgebraicTopology AlgebraicTopology.Singular
open scoped Manifold ContDiff
namespace HodgeLean.Foundations.Program.G34Native

/-- Integral homology functionals have the same value on classes with the same
specified period, since the kernel of the period marking is torsion. -/
theorem integral_functional_eq_of_period_eq
    {T : Type} [TopologicalSpace T] [T2Space T] [CompactSpace T]
    [ConnectedSpace T] [ChartedSpace ℂ T] [IsManifold 𝓘(ℂ, ℂ) ω T]
    (P : b6m_H1 T →ₗ[ℤ] b3_periodLattice ℂ T)
    (hP : ∀ γ : b3_SmoothLoop ℂ T,
      P (b6m_loopClass T γ) = b3_latticePeriod ℂ T γ)
    (l : b6m_H1 T →ₗ[ℤ] ℤ) {a b : b6m_H1 T} (hab : P a = P b) :
    l a = l b := by
  let F : b6m_H1 T →ₗ[ℤ] (b3_HolForm ℂ T → ℂ) :=
    (b3_periodLattice ℂ T).toIntSubmodule.subtype.comp P
  have hF : ∀ γ : b3_SmoothLoop ℂ T,
      F (b6m_loopClass T γ) = b3_period ℂ T γ :=
    fun γ ↦ congrArg Subtype.val (hP γ)
  have hz : F (a - b) = 0 := by
    change (P (a - b)).val = 0
    rw [map_sub, hab, sub_self]
    rfl
  obtain ⟨n, hn, hx⟩ := (b6m_period_zero_iff_torsion T F hF (a - b)).mp hz
  have he : n • l (a - b) = 0 := by
    rw [← map_zsmul, hx, map_zero]
  have hl : l (a - b) = 0 := (smul_eq_zero.mp he).resolve_left hn
  exact sub_eq_zero.mp ((map_sub l a b).symm.trans hl)

/-- Cocycles evaluate equally on cycles with the same specified period, including
cycles whose homology classes may differ by torsion. -/
theorem cocycle_eval_eq_of_period_eq
    {T : Type} [TopologicalSpace T] [T2Space T] [CompactSpace T]
    [ConnectedSpace T] [ChartedSpace ℂ T] [IsManifold 𝓘(ℂ, ℂ) ω T]
    (P : b6m_H1 T →ₗ[ℤ] b3_periodLattice ℂ T)
    (hP : ∀ γ : b3_SmoothLoop ℂ T,
      P (b6m_loopClass T γ) = b3_latticePeriod ℂ T γ)
    (φ : Simplicial.Cochain ℤ (TopCat.toSSet.obj (TopCat.of T)) 1)
    (hφ : φ.comp (Simplicial.boundary ℤ 1) = 0)
    (z z' : LinearMap.ker ((SingularChainComplex ℤ (TopCat.of T)).sc 1).g.hom)
    (hzz' : P (((SingularChainComplex ℤ (TopCat.of T)).sc 1).moduleCatHomologyClass z) =
      P (((SingularChainComplex ℤ (TopCat.of T)).sc 1).moduleCatHomologyClass z')) :
    φ z.1 = φ z'.1 := by
  obtain ⟨l, hl⟩ := b6m_descIntegralCocycle ℤ
    ((SingularChainComplex ℤ (TopCat.of T)).sc 1) ℤ φ (by
      change φ.comp ((SingularChainComplex ℤ (TopCat.of T)).d
        ((ComplexShape.down ℕ).prev 1) 1).hom = 0
      rw [ChainComplex.prev ℕ 1]
      exact hφ)
  exact (hl z).symm.trans ((integral_functional_eq_of_period_eq P hP l hzz').trans (hl z'))

end HodgeLean.Foundations.Program.G34Native
