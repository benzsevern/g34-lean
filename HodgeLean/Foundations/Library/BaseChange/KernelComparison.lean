module

public import Mathlib.LinearAlgebra.Prod
public import Mathlib.LinearAlgebra.Quotient.Basic

@[expose] public section

/-! # Kernel comparisons from a commutative square

Only bijectivity in degree zero and injectivity in degree one are needed.
This applies to chartwise comparisons independently of finiteness.
-/
noncomputable section
namespace TwoChartCech
universe u v
variable {R : Type u} [CommRing R]
  {C₀ C₁ D₀ D₁ : Type v}
  [AddCommGroup C₀] [AddCommGroup C₁] [AddCommGroup D₀] [AddCommGroup D₁]
  [Module R C₀] [Module R C₁] [Module R D₀] [Module R D₁]

/-- The original degree-zero map of a commuting square restricts to its kernels. -/
def kernelComparison (d : C₀ →ₗ[R] C₁) (e : D₀ →ₗ[R] D₁)
    (a : C₀ →ₗ[R] D₀) (b : C₁ →ₗ[R] D₁) (h : e.comp a = b.comp d) :
    LinearMap.ker d →ₗ[R] LinearMap.ker e :=
  LinearMap.codRestrict _ (a.comp (LinearMap.ker d).subtype) (fun x => by
    apply LinearMap.mem_ker.mpr
    change (e.comp a) x.val = 0
    rw [h, LinearMap.comp_apply, LinearMap.mem_ker.mp x.property, map_zero])

/-- Bijective degree-zero and injective degree-one comparisons suffice for
a bijective kernel comparison. -/
theorem kernelComparison_bijective (d : C₀ →ₗ[R] C₁) (e : D₀ →ₗ[R] D₁)
    (a : C₀ →ₗ[R] D₀) (b : C₁ →ₗ[R] D₁) (h : e.comp a = b.comp d)
    (ha : Function.Bijective a) (hb : Function.Injective b) :
    Function.Bijective (kernelComparison d e a b h) := by
  constructor
  · intro x y hxy
    apply Subtype.ext
    exact ha.injective (congrArg Subtype.val hxy)
  · intro y
    obtain ⟨x, hx⟩ := ha.surjective y.val
    have hd : d x = 0 := by
      apply hb
      calc
        b (d x) = e (a x) := (LinearMap.congr_fun h x).symm
        _ = 0 := hx ▸ LinearMap.mem_ker.mp y.property
        _ = b 0 := (map_zero b).symm
    exact ⟨⟨x, LinearMap.mem_ker.mpr hd⟩, Subtype.ext hx⟩

#print axioms kernelComparison
#print axioms kernelComparison_bijective
end TwoChartCech
