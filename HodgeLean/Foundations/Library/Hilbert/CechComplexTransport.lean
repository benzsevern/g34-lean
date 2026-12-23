module

public import HodgeLean.Foundations.Library.Hilbert.CechTransport

@[expose] public section

/-! # Native cohomology transport between covers of different lengths -/
noncomputable section
open ProjSpaceCech
namespace HodgeLean.Foundations.Library.Hilbert

/-- The chain isomorphism restricted to actual native cocycle spaces. -/
def nativeCocycleEquiv {n m : ℕ} (D : GradedModule ℂ n) (E : GradedModule ℂ m)
    (e : ∀ i, GradedModule.cochain D i ≃ₗ[ℂ] GradedModule.cochain E i)
    (he : ∀ i, (e (i + 1)).toLinearMap.comp (GradedModule.d D i) =
      (GradedModule.d E i).comp (e i).toLinearMap) (i : ℕ) :
    LinearMap.ker (GradedModule.d D i) ≃ₗ[ℂ] LinearMap.ker (GradedModule.d E i) where
  toFun x := ⟨e i x, LinearMap.mem_ker.mpr (by
    have h := LinearMap.congr_fun (he i) x
    change e (i + 1) (GradedModule.d D i x) = GradedModule.d E i (e i x) at h
    rw [x.2, map_zero] at h
    exact h.symm)⟩
  invFun x := ⟨(e i).symm x, LinearMap.mem_ker.mpr (by
    apply (e (i + 1)).injective
    rw [map_zero]
    have h := LinearMap.congr_fun (he i) ((e i).symm x)
    change e (i + 1) (GradedModule.d D i ((e i).symm x)) =
      GradedModule.d E i (e i ((e i).symm x)) at h
    rw [LinearEquiv.apply_symm_apply, x.2] at h
    exact h)⟩
  left_inv x := Subtype.ext ((e i).symm_apply_apply x)
  right_inv x := Subtype.ext ((e i).apply_symm_apply x)
  map_add' _ _ := Subtype.ext (map_add _ _ _)
  map_smul' _ _ := Subtype.ext (map_smul _ _ _)

/-- Checked: a native cochain isomorphism identifies actual cohomology
quotients, including H⁰, even when the covers have different lengths.
Source: Hartshorne III.4, cohomology invariance under a chain isomorphism. -/
def nativeCohomologyEquiv {n m : ℕ} (D : GradedModule ℂ n) (E : GradedModule ℂ m)
    (e : ∀ i, GradedModule.cochain D i ≃ₗ[ℂ] GradedModule.cochain E i)
    (he : ∀ i, (e (i + 1)).toLinearMap.comp (GradedModule.d D i) =
      (GradedModule.d E i).comp (e i).toLinearMap) :
    ∀ i, GradedModule.H D i ≃ₗ[ℂ] GradedModule.H E i
  | 0 => nativeCocycleEquiv D E e he 0
  | i + 1 => by
    let K := nativeCocycleEquiv D E e he (i + 1)
    apply Submodule.Quotient.equiv _ _ K
    ext z
    constructor
    · rintro ⟨x, ⟨g, hg⟩, rfl⟩
      refine ⟨e i g, ?_⟩
      have h := LinearMap.congr_fun (he i) g
      change e (i + 1) (GradedModule.d D i g) = GradedModule.d E i (e i g) at h
      change GradedModule.d E i (e i g) = e (i + 1) x
      rw [← h, hg]
      rfl
    · rintro ⟨g, hg⟩
      refine ⟨K.symm z, ?_, K.apply_symm_apply z⟩
      refine ⟨(e i).symm g, ?_⟩
      apply (e (i + 1)).injective
      have h := LinearMap.congr_fun (he i) ((e i).symm g)
      change e (i + 1) (GradedModule.d D i ((e i).symm g)) =
        GradedModule.d E i (e i ((e i).symm g)) at h
      change e (i + 1) (GradedModule.d D i ((e i).symm g)) = e (i + 1) ((e (i + 1)).symm z)
      rw [h, LinearEquiv.apply_symm_apply, LinearEquiv.apply_symm_apply, hg]
      rfl

#print axioms nativeCocycleEquiv
#print axioms nativeCohomologyEquiv
end HodgeLean.Foundations.Library.Hilbert
