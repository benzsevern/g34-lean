module

public import HodgeLean.Foundations.Motives.CorrespondencePrimePushLocalRank
public import HodgeLean.Foundations.Program.SchoenCycleC1ComplexGenericEtaleHelpers

@[expose] public section

/-! # Finite etale coordinates retaining the original prime degree
-/
noncomputable section
open CategoryTheory AlgebraicGeometry AlgebraicGeometry.ComplexPoint TopologicalSpace Classical
open HodgeLean.RealDefs HodgeLean.Adapters
namespace HodgeLean.Foundations.Motives
set_option maxHeartbeats 400000
set_option synthInstance.maxHeartbeats 400000
set_option maxRecDepth 4000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

/-- A positive-degree proper prime has finite etale coordinates inside smooth
component neighbourhoods, with rank equal to the original generic degree.
Source: Fulton, Intersection Theory, second edition, §1.4; generic separability
in characteristic zero, as in `s2e_c1_complex_finite_exists_etale_base_open`. -/
theorem positive_degree_component_finite_etale_original_degree {X Y : Over (Spec ↧ℂ)}
    [LocallyOfFiniteType X.hom] [LocallyOfFiniteType Y.hom]
    (f : X ⟶ Y) [IsProper f.left] (w : X.left) (hdeg : 0 < a1p_degree f.left w) :
    ∃ h : a2r_component X w ⟶ a2r_component Y (f.left w),
      h.left ≫ cycleComponentι Y.left (f.left w) = cycleComponentι X.left w ≫ f.left ∧
      ∃ V : (a2r_component Y (f.left w)).left.Opens,
        genericPoint (a2r_component Y (f.left w)).left ∈ V ∧ IsAffineOpen V ∧
          IsFinite (h.left ∣_ V) ∧ Flat (h.left ∣_ V) ∧
          Smooth (V.ι ≫ (a2r_component Y (f.left w)).hom) ∧
          Smooth ((h.left ⁻¹ᵁ V).ι ≫ (a2r_component X w).hom) ∧
          ∃ U : V.toScheme.Opens, (U : Set V.toScheme).Nonempty ∧ IsAffineOpen U ∧
            IsFinite ((h.left ∣_ V) ∣_ U) ∧ Etale ((h.left ∣_ V) ∣_ U) ∧
            ∀ y : U.toScheme, ((h.left ∣_ V) ∣_ U).finrank y = a1p_degree f.left w := by
  obtain ⟨h, hcomm, V, hy, hV, hfin, hflat, hsmY, hsmX, _, _, _⟩ :=
    positive_degree_component_smooth_finite_flat_original_degree f w hdeg
  letI : Nonempty V := ⟨⟨_, hy⟩⟩
  letI : IsFinite (h.left ∣_ V) := hfin
  letI : Flat (h.left ∣_ V) := hflat
  letI : Surjective (h.left ∣_ V) :=
    component_finite_flat_surjective_of_positive_degree f w hdeg h hcomm V hy hV
  let XV := openScheme (a2r_component X w) (h.left ⁻¹ᵁ V)
  let YV := openScheme (a2r_component Y (f.left w)) V
  let g : XV ⟶ YV := Over.homMk (h.left ∣_ V) (by
    change (h.left ∣_ V) ≫ (V.ι ≫ (a2r_component Y (f.left w)).hom) =
      (h.left ⁻¹ᵁ V).ι ≫ (a2r_component X w).hom
    rw [← Category.assoc, morphismRestrict_ι, Category.assoc, Over.w h])
  haveI : Nonempty XV.left := by
    obtain ⟨x, hx⟩ := (h.left ∣_ V).surjective ⟨_, hy⟩
    exact ⟨x⟩
  haveI : IsIntegral XV.left := isIntegral_of_isOpenImmersion (h.left ⁻¹ᵁ V).ι
  letI : Nonempty YV.left := ⟨⟨_, hy⟩⟩
  letI : Smooth YV.hom := hsmY
  haveI : IsIntegral YV.left := isIntegral_of_isOpenImmersion V.ι
  letI : IrreducibleSpace (h.left ⁻¹ᵁ V) :=
    inferInstanceAs (IrreducibleSpace XV.left)
  haveI : IsFinite g.left := hfin
  haveI : Surjective g.left := inferInstanceAs (Surjective (h.left ∣_ V))
  haveI : IsLocallyNoetherian YV.left :=
    LocallyOfFiniteType.isLocallyNoetherian YV.hom
  obtain ⟨W, hW, _, hEt⟩ :=
    HodgeLean.Foundations.Program.s2e_c1_complex_finite_exists_etale_base_open XV YV g
  obtain ⟨z, hz⟩ := hW
  obtain ⟨U, hU, hzU, hUW⟩ := exists_isAffineOpen_mem_and_subset (X := YV.left) hz
  letI : Etale (g.left ∣_ W) := hEt
  have hEtU : Etale (g.left ∣_ U) := by
    have hh := (MorphismProperty.arrow_mk_iso_iff @Etale
      (morphismRestrictRestrict g.left W (W.ι ⁻¹ᵁ U))).mp
      (inferInstanceAs (Etale ((g.left ∣_ W) ∣_ (W.ι ⁻¹ᵁ U))))
    have he : W.ι ''ᵁ (W.ι ⁻¹ᵁ U) = U := by
      ext x
      constructor
      · rintro ⟨y, hy, rfl⟩
        exact hy
      · intro hx
        exact ⟨⟨x, hUW hx⟩, hx, rfl⟩
    rwa [he] at hh
  letI : Etale (g.left ∣_ U) := hEtU
  letI : Nonempty U := ⟨⟨z, hzU⟩⟩
  haveI : Nonempty (g.left ⁻¹ᵁ U) := by
    obtain ⟨x, hx⟩ := g.left.surjective z
    exact ⟨⟨x, by change g.left x ∈ U; rwa [hx]⟩⟩
  refine ⟨h, hcomm, V, hy, hV, hfin, hflat, hsmY, hsmX, U,
    ⟨z, hzU⟩, hU, inferInstance, hEtU, ?_⟩
  intro y
  letI : IsAffine U.toScheme := hU
  have hxgen : genericPoint (g.left ⁻¹ᵁ U).toScheme ∈
      genericPoints (g.left ⁻¹ᵁ U).toScheme := by
    rw [genericPoints_eq_singleton]
    exact Set.mem_singleton _
  have hdom := flat_image_mem_genericPoints (g.left ∣_ U) _ hxgen
  rw [genericPoints_eq_singleton, Set.mem_singleton_iff] at hdom
  change (g.left ∣_ U).finrank y = _
  rw [affine_finrank_eq_degree (g.left ∣_ U) hdom y,
    generic_degree_morphismRestrict g.left U]
  change a1p_degree (h.left ∣_ V) (genericPoint (h.left ⁻¹ᵁ V).toScheme) = _
  rw [generic_degree_morphismRestrict h.left V, component_factor_degree f w h hcomm]

end HodgeLean.Foundations.Motives
