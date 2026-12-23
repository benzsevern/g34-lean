module

public import HodgeLean.Foundations.Library.ChernWhitney.LineClass
import HodgeLean.Foundations.Library.ChernWhitney.ChartTransport
import HodgeLean.Foundations.Library.BundleThom.ChartDomainGluingHelpers
import HodgeLean.Foundations.Library.BundleThom.EmptyPairCoclassHelpers

/-! # Proof target for the first Chern class under a fibrewise linear isomorphism -/

public section

open CategoryTheory AlgebraicTopology.Singular Bundle
open HodgeLean.Foundations.BundleThom HodgeLean.Foundations.BundleResolution

namespace HodgeLean.Foundations.Library.ChernWhitney

theorem lineFirstChern_eq_of_fibrewiseLinearEquiv_aux
    {T : Type} [TopologicalSpace T] [CompactSpace T] [T2Space T]
    (E F : I1ComplexBundle T 1) (φ : ∀ t, E.fibre t ≃ₗ[ℂ] F.fibre t)
    (hφ : Continuous (fun z : Bundle.TotalSpace (Fin 1 → ℂ) E.fibre ↦
      (⟨z.proj, φ z.proj z.2⟩ : Bundle.TotalSpace (Fin 1 → ℂ) F.fibre)))
    (hφsymm : Continuous (fun z : Bundle.TotalSpace (Fin 1 → ℂ) F.fibre ↦
      (⟨z.proj, (φ z.proj).symm z.2⟩ : Bundle.TotalSpace (Fin 1 → ℂ) E.fibre))) :
    lineFirstChern E = lineFirstChern F := by
  classical
  -- The isomorphism as a homeomorphism of total spaces over the identity.
  let Φ : TotalSpace (Fin 1 → ℂ) E.fibre ≃ₜ TotalSpace (Fin 1 → ℂ) F.fibre :=
    { toFun := fun z ↦ ⟨z.proj, φ z.proj z.2⟩
      invFun := fun z ↦ ⟨z.proj, (φ z.proj).symm z.2⟩
      left_inv := fun z ↦ by
        cases z
        simp only [LinearEquiv.symm_apply_apply]
      right_inv := fun z ↦ by
        cases z
        simp only [LinearEquiv.apply_symm_apply]
      continuous_toFun := hφ
      continuous_invFun := hφsymm }
  let f : TopPair.ofSubset (X := i1_totalSpace 1 E.fibre) (i1_zeroSupport 1 E.fibre)ᶜ ⟶
      TopPair.ofSubset (X := i1_totalSpace 1 F.fibre) (i1_zeroSupport 1 F.fibre)ᶜ :=
    TopPair.ofSubsetHom (TopCat.ofHom ⟨Φ, Φ.continuous⟩) (fun z hz hzero ↦
      hz ((φ z.proj).map_eq_zero_iff.mp hzero))
  -- The charts of `F`, and the same charts moved back to `E` along `Φ`.
  let d (b : T) := trivializationAt (Fin 1 → ℂ) F.fibre b
  let e (b : T) : Trivialization (Fin 1 → ℂ)
      (TotalSpace.proj : TotalSpace (Fin 1 → ℂ) E.fibre → T) :=
    (d b).compHomeomorph Φ
  have hlin : ∀ b, (e b).IsLinear ℂ := fun b ↦ ⟨fun x hx ↦
    ((IsLinearMap.mk' _ ((d b).linear ℂ hx)).comp (φ x).toLinearMap).isLinear⟩
  let a (b : T) : i1_chartPair 1 E.fibre (e b) ⟶ i1_chartPair 1 F.fibre (d b) :=
    TopPair.ofSubsetHom (TopCat.ofHom ⟨fun v ↦ ⟨Φ v.1, v.2⟩,
      (Φ.continuous.comp continuous_subtype_val).subtype_mk _⟩)
      (fun v hv hzero ↦ hv ((φ v.1.proj).map_eq_zero_iff.mp hzero))
  have hthom : relativeCohomologyMap ℚ (2 * 1) f (i1_bundleThom 1 F.fibre) =
      i1_bundleThom 1 E.fibre := by
    cases isEmpty_or_nonempty T with
    | inl hT =>
      have : IsEmpty (TotalSpace (Fin 1 → ℂ) E.fibre) := ⟨fun z ↦ isEmptyElim z.proj⟩
      have : IsEmpty (TopPair.ofSubset (X := i1_totalSpace 1 E.fibre)
          (i1_zeroSupport 1 E.fibre)ᶜ).fst := by
        change IsEmpty (TotalSpace (Fin 1 → ℂ) E.fibre)
        infer_instance
      have := i1_relativeCohomology_subsingleton_of_isEmpty
        (TopPair.ofSubset (X := i1_totalSpace 1 E.fibre) (i1_zeroSupport 1 E.fibre)ᶜ) (2 * 1)
      exact Subsingleton.elim _ _
    | inr hT =>
      obtain ⟨s, hcov⟩ := i1_bundle_finite_chartSource_cover 1 F.fibre
      have hs : s.Nonempty := by
        obtain ⟨b, hb, _⟩ := hcov (zeroSection (Fin 1 → ℂ) F.fibre (Classical.arbitrary T))
        exact ⟨b, hb⟩
      exact bundleThom_pullback_of_chart_squares E F one_pos f e d s hs
        (fun z ↦ hcov (Φ z)) a (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)
  have hzero : TopCat.ofHom (i1_zeroSection 1 E.fibre) ≫ TopPair.Hom.fst f =
      𝟙 (TopCat.of T) ≫ TopCat.ofHom (i1_zeroSection 1 F.fibre) := by
    ext b
    change (⟨b, φ b 0⟩ : TotalSpace (Fin 1 → ℂ) F.fibre) = ⟨b, 0⟩
    rw [map_zero]
  have h := bundleEuler_of_supported_pullback 1 E.fibre f (𝟙 (TopCat.of T))
    (TopCat.ofHom (i1_zeroSection 1 F.fibre)) (i1_bundleThom 1 F.fibre) hzero hthom
  rw [cohomologyMap_id, LinearMap.id_apply] at h
  exact h

#print axioms lineFirstChern_eq_of_fibrewiseLinearEquiv_aux

end HodgeLean.Foundations.Library.ChernWhitney
