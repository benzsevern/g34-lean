module

public import HodgeLean.Foundations.Program.PrymSelectedRealizationReferenceInterfaces
public import HodgeLean.Foundations.Program.PrymVariationLatticeDefs

@[expose] public section


noncomputable section
open scoped TensorProduct
namespace HodgeLean.Foundations.Program

theorem g32y_scaled_on_saturation {M : Type*} [AddCommGroup M] [Module.Free ℤ M]
    (T : M →ₗ[ℤ] M) (N : ℤ) (hT : ∀ x, T (T x) = N • T x)
    (v : M) (hv : v ∈ b63l_saturation (LinearMap.range T)) : T v = N • v := by
  obtain ⟨n, hn, y, hy⟩ := hv
  apply smul_right_injective M hn
  calc
    n • T v = T (n • v) := (map_smul T n v).symm
    _ = T (T y) := by rw [hy]
    _ = N • T y := hT y
    _ = n • (N • v) := by rw [hy, smul_comm N n v]

theorem g32y_saturated_projection {M : Type*} [AddCommGroup M] [Module.Free ℤ M]
    (T : M →ₗ[ℤ] M) (N : ℤ) (hT : ∀ x, T (T x) = N • T x) :
    ∃ q : M →ₗ[ℤ] b63l_saturation (LinearMap.range T),
      (b63l_saturation (LinearMap.range T)).subtype ∘ₗ q = T ∧
        q ∘ₗ (b63l_saturation (LinearMap.range T)).subtype = N • LinearMap.id := by
  let q := T.codRestrict (b63l_saturation (LinearMap.range T))
    (fun x ↦ ⟨1, one_ne_zero, ⟨x, by rw [one_smul]⟩⟩)
  refine ⟨q, rfl, ?_⟩
  apply LinearMap.ext
  intro v
  apply Subtype.ext
  exact g32y_scaled_on_saturation T N hT v v.property

theorem g32y_saturated_marking_retraction {L M : Type*} [AddCommGroup L] [AddCommGroup M]
    [Module.Free ℤ M] (T : M →ₗ[ℤ] M) (N : ℤ) (hT : ∀ x, T (T x) = N • T x)
    (E : L ≃ₗ[ℤ] b63l_saturation (LinearMap.range T)) :
    ∃ p : M →ₗ[ℤ] L,
      (b63l_saturation (LinearMap.range T)).subtype ∘ₗ E.toLinearMap ∘ₗ p = T ∧
        p ∘ₗ (b63l_saturation (LinearMap.range T)).subtype ∘ₗ E.toLinearMap = N • LinearMap.id := by
  obtain ⟨q, hq, hret⟩ := g32y_saturated_projection T N hT
  let p := E.symm.toLinearMap ∘ₗ q
  refine ⟨p, ?_, ?_⟩
  · apply LinearMap.ext
    intro x
    change (E (E.symm (q x))).val = T x
    rw [E.apply_symm_apply]
    exact LinearMap.congr_fun hq x
  · apply LinearMap.ext
    intro x
    apply E.injective
    change E (E.symm (q (E x).val)) = E (N • x)
    rw [E.apply_symm_apply, map_smul]
    exact LinearMap.congr_fun hret (E x)

end HodgeLean.Foundations.Program
