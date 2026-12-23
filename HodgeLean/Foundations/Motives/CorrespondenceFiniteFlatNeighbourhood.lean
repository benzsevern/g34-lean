module

public import HodgeLean.Foundations.Motives.CorrespondenceGenericFinite
public import HodgeLean.Foundations.Library.Mathlib.GenericFlatSmooth

@[expose] public section

/-! # Finite flat neighbourhoods of proper generic fibres
-/

noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry TopologicalSpace
open HodgeLean.RealDefs HodgeLean.Adapters
namespace HodgeLean.Foundations.Motives
set_option maxHeartbeats 400000
universe u

/-- Restriction to an open target preserves finiteness of a chosen fibre.
Source: Mathlib, morphismRestrict_base_coe; open immersions are injective. -/
theorem finite_fibre_morphismRestrict {X Y : Scheme.{u}} (f : X ⟶ Y)
    (U : Y.Opens) (y : Y) (hy : y ∈ U) (hf : (f ⁻¹' {y}).Finite) :
    ((f ∣_ U) ⁻¹' {(⟨y, hy⟩ : U.toScheme)}).Finite := by
  have hi : Function.Injective (f ⁻¹ᵁ U).ι := (f ⁻¹ᵁ U).ι.isEmbedding.injective
  apply (Set.Finite.preimage hi.injOn hf).subset
  intro x hx
  have he : (f ∣_ U) x = (⟨y, hy⟩ : U.toScheme) := Set.mem_singleton_iff.mp hx
  have hv := congrArg Subtype.val he
  change f ((f ⁻¹ᵁ U).ι x) = y
  exact (morphismRestrict_base_coe f U x).symm.trans hv

/-- Finite flat double restriction transports to the corresponding open of the original target.
Source: Mathlib, morphismRestrictRestrict; invariance under isomorphisms. -/
theorem finite_flat_morphismRestrict_image {X Y : Scheme.{u}} (f : X ⟶ Y)
    (U : Y.Opens) (V : U.toScheme.Opens)
    [IsFinite (f ∣_ U ∣_ V)] [Flat (f ∣_ U ∣_ V)] :
    IsFinite (f ∣_ U.ι ''ᵁ V) ∧ Flat (f ∣_ U.ι ''ᵁ V) := by
  haveI : MorphismProperty.RespectsIso (@AlgebraicGeometry.IsFinite.{u}) := by
    apply MorphismProperty.RespectsIso.mk
    · intro X Y Z e g hg
      letI := hg
      infer_instance
    · intro X Y Z e g hg
      letI := hg
      infer_instance
  haveI : MorphismProperty.RespectsIso (@AlgebraicGeometry.Flat.{u}) := by
    apply MorphismProperty.RespectsIso.mk
    · intro X Y Z e g hg
      letI := hg
      infer_instance
    · intro X Y Z e g hg
      letI := hg
      infer_instance
  exact ⟨(MorphismProperty.arrow_mk_iso_iff (P := @AlgebraicGeometry.IsFinite.{u})
      (morphismRestrictRestrict f U V)).mp inferInstance,
    (MorphismProperty.arrow_mk_iso_iff (P := @AlgebraicGeometry.Flat.{u})
      (morphismRestrictRestrict f U V)).mp inferInstance⟩

/-- A proper map with finite generic fibre over an integral Noetherian target is finite flat on an affine neighbourhood of that generic point.
Source: EGA IV, Théorème 6.9.1; EGA IV, 8.11.1. -/
theorem proper_finite_generic_fibre_flat_neighbourhood
    {X Y : Scheme.{u}} [IsIntegral Y] [IsLocallyNoetherian Y]
    (f : X ⟶ Y) [IsProper f] (hf : (f ⁻¹' {genericPoint Y}).Finite) :
    ∃ V : Y.Opens, genericPoint Y ∈ V ∧ IsAffineOpen V ∧
      IsFinite (f ∣_ V) ∧ Flat (f ∣_ V) := by
  obtain ⟨U, hU, hflat⟩ := gfs_exists_flat_over_dense_open f
  have hyU : genericPoint Y ∈ U :=
    ((genericPoint_spec Y).mem_open_set_iff U.isOpen).mpr (by simpa using hU.nonempty)
  haveI : Flat (f ∣_ U) := hflat
  obtain ⟨V, hyV, hV, hfinite⟩ := a3sv_exists_affine_finite_neighborhood (f ∣_ U)
    (⟨genericPoint Y, hyU⟩ : U.toScheme) (finite_fibre_morphismRestrict f U _ hyU hf)
  haveI : IsFinite (f ∣_ U ∣_ V) := hfinite
  obtain ⟨hfin, hfl⟩ := finite_flat_morphismRestrict_image f U V
  exact ⟨U.ι ''ᵁ V, ⟨⟨genericPoint Y, hyU⟩, hyV, rfl⟩,
    hV.image_of_isOpenImmersion U.ι, hfin, hfl⟩

/-- Equal-dimensional proper integral complex schemes have finite flat affine coordinates near the target generic point.
Source: EGA IV, Théorème 6.9.1; Fulton, Intersection Theory, second edition, §1.7. -/
theorem proper_generic_finite_flat_affine_sections {X Y : Over (Spec ↧ℂ)}
    [IsIntegral X.left] [IsIntegral Y.left]
    [LocallyOfFiniteType X.hom] [LocallyOfFiniteType Y.hom]
    (f : X ⟶ Y) [IsProper f.left]
    (hdim : Order.height (genericPoint Y.left) = Order.height (genericPoint X.left)) :
    ∃ V : Y.left.Opens, genericPoint Y.left ∈ V ∧ IsAffineOpen V ∧
      Flat (f.left ∣_ V) ∧ IsAffineOpen (f.left ⁻¹ᵁ V) ∧ (f.left.app V).hom.Finite := by
  obtain ⟨V, hy, hV, hfin, hflat⟩ := proper_finite_generic_fibre_flat_neighbourhood f.left
    (generic_fibre_finite f hdim)
  haveI : IsFinite (f.left ∣_ V) := hfin
  exact ⟨V, hy, hV, hflat, a3sv_finite_restrict_sections f.left V hV⟩

/-- Every prime cycle of positive proper pushforward degree has a finite flat affine neighbourhood on its image component.
Source: Fulton, Intersection Theory, second edition, §1.4 and Proposition 1.7. -/
theorem positive_degree_component_finite_flat_affine {X Y : Over (Spec ↧ℂ)}
    [LocallyOfFiniteType X.hom] [LocallyOfFiniteType Y.hom]
    (f : X ⟶ Y) [IsProper f.left] (w : X.left) (hdeg : 0 < a1p_degree f.left w) :
    ∃ h : a2r_component X w ⟶ a2r_component Y (f.left w),
      h.left ≫ cycleComponentι Y.left (f.left w) = cycleComponentι X.left w ≫ f.left ∧
      ∃ V : (a2r_component Y (f.left w)).left.Opens,
        genericPoint (a2r_component Y (f.left w)).left ∈ V ∧ IsAffineOpen V ∧
          IsFinite (h.left ∣_ V) ∧ Flat (h.left ∣_ V) ∧
          IsAffineOpen (h.left ⁻¹ᵁ V) ∧ (h.left.app V).hom.Finite := by
  obtain ⟨h, hcomm⟩ := a2r_exists_restrict f w
  haveI : IsProper (cycleComponentι X.left w ≫ f.left) := inferInstance
  haveI : IsProper (h.left ≫ cycleComponentι Y.left (f.left w)) := hcomm ▸ inferInstance
  haveI : IsProper h.left := IsProper.of_comp h.left (cycleComponentι Y.left (f.left w))
  have hdim : Order.height (genericPoint (a2r_component Y (f.left w)).left) =
      Order.height (genericPoint (a2r_component X w).left) := by
    change Order.height (genericPoint (cycleComponent Y.left (f.left w))) =
      Order.height (genericPoint (cycleComponent X.left w))
    rw [a2r_height_cycleComponent_genericPoint, a2r_height_cycleComponent_genericPoint]
    exact (a1p_degree_pos_iff f w).mp hdeg
  obtain ⟨V, hy, hV, hfin, hflat⟩ := proper_finite_generic_fibre_flat_neighbourhood h.left
    (generic_fibre_finite h hdim)
  haveI : IsFinite (h.left ∣_ V) := hfin
  exact ⟨h, hcomm, V, hy, hV, hfin, hflat, a3sv_finite_restrict_sections h.left V hV⟩

/-- Compatible target opens in a cartesian square give compatible source opens.
Source: Mathlib, Scheme.Hom.comp_preimage. -/
theorem cartesian_base_open_le {X Y X' Y' : Scheme.{u}}
    {f : X ⟶ Y} {g : Y' ⟶ Y} {g' : X' ⟶ X} {f' : X' ⟶ Y'}
    (hs : IsPullback g' f' f g) (V : Y.Opens) (B : Y'.Opens) (hB : B ≤ g ⁻¹ᵁ V) :
    f' ⁻¹ᵁ B ≤ g' ⁻¹ᵁ (f ⁻¹ᵁ V) := by
  calc
    f' ⁻¹ᵁ B ≤ f' ⁻¹ᵁ (g ⁻¹ᵁ V) := f'.preimage_mono hB
    _ = g' ⁻¹ᵁ (f ⁻¹ᵁ V) := by simp only [← Scheme.Hom.comp_preimage, hs.w]

/-- A cartesian square remains cartesian after restriction to compatible target opens.
Source: Mathlib, Scheme.Hom.isPullback_resLE. -/
theorem isPullback_morphismRestrict_base_open {X Y X' Y' : Scheme.{u}}
    {f : X ⟶ Y} {g : Y' ⟶ Y} {g' : X' ⟶ X} {f' : X' ⟶ Y'}
    (hs : IsPullback g' f' f g) (V : Y.Opens) (B : Y'.Opens) (hB : B ≤ g ⁻¹ᵁ V) :
    IsPullback (g'.resLE (f ⁻¹ᵁ V) (f' ⁻¹ᵁ B) (cartesian_base_open_le hs V B hB))
      (f' ∣_ B) (f ∣_ V) (g.resLE V B hB) := by
  have hb := cartesian_base_open_le hs V B hB
  have h := Scheme.Hom.isPullback_resLE hs (US := V) (UT := B)
    (UX := f ⁻¹ᵁ V) (UY := f' ⁻¹ᵁ B) hB le_rfl (inf_eq_right.mpr hb).symm
  simpa only [Scheme.Hom.resLE_eq_morphismRestrict] using h

end HodgeLean.Foundations.Motives
