module

public import HodgeLean.Foundations.Motives.CorrespondencePrimePushGenericDegree

@[expose] public section

/-! # Smooth component neighbourhoods for proper prime transport
-/
noncomputable section
open CategoryTheory AlgebraicGeometry AlgebraicGeometry.ComplexPoint TopologicalSpace Classical
open HodgeLean.RealDefs HodgeLean.Adapters
namespace HodgeLean.Foundations.Motives
set_option maxHeartbeats 400000
set_option maxRecDepth 4000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

/-- A source neighbourhood of the unique generic-fibre point contains the full preimage
of a target generic neighbourhood for a proper equal-dimensional map.
Source: Hartshorne, Algebraic Geometry, Exercise II.3.20; proper maps are universally closed. -/
theorem proper_generic_neighbourhood_preimage {X Y : Over (Spec ↧ℂ)}
    [IsIntegral X.left] [IsIntegral Y.left]
    [LocallyOfFiniteType X.hom] [LocallyOfFiniteType Y.hom]
    (f : X ⟶ Y) [IsProper f.left]
    (hdim : Order.height (genericPoint Y.left) = Order.height (genericPoint X.left))
    (U : X.left.Opens) (hU : genericPoint X.left ∈ U) :
    ∃ V : Y.left.Opens, genericPoint Y.left ∈ V ∧ f.left ⁻¹ᵁ V ≤ U := by
  let V : Y.left.Opens :=
    ⟨(f.left '' (U : Set X.left)ᶜ)ᶜ, (f.left.isClosedMap _ U.isOpen.isClosed_compl).isOpen_compl⟩
  refine ⟨V, ?_, ?_⟩
  · rintro ⟨x, hx, he⟩
    exact hx ((point_over_generic_of_equal_dimensions f hdim x he) ▸ hU)
  · intro x hx
    by_contra hnot
    exact hx ⟨x, hnot, rfl⟩

/-- Restricting the source inside the actual smooth locus yields a smooth structural map.
Source: Mathlib, Scheme.Hom.preimage_smoothLocus_eq. -/
theorem smooth_open_of_le_smoothLocus {A B : Scheme} (g : A ⟶ B)
    [LocallyOfFinitePresentation g] (U : A.Opens) (hU : U ≤ g.smoothLocus) :
    Smooth (U.ι ≫ g) := by
  apply Scheme.Hom.smoothLocus_eq_top_iff.mp
  rw [← Scheme.Hom.preimage_smoothLocus_eq]
  apply top_le_iff.mp
  intro x _
  exact hU x.property

/-- A proper equal-dimensional map of integral complex schemes has a target generic
neighbourhood on which both the source and target structural maps are smooth.
Source: Hartshorne, Algebraic Geometry, Exercise II.3.20; generic smoothness over a perfect field. -/
theorem proper_generic_simultaneous_smooth {X Y : Over (Spec ↧ℂ)}
    [IsIntegral X.left] [IsIntegral Y.left]
    [LocallyOfFiniteType X.hom] [LocallyOfFiniteType Y.hom]
    (f : X ⟶ Y) [IsProper f.left]
    (hdim : Order.height (genericPoint Y.left) = Order.height (genericPoint X.left)) :
    ∃ V : Y.left.Opens, genericPoint Y.left ∈ V ∧
      Smooth (V.ι ≫ Y.hom) ∧ Smooth ((f.left ⁻¹ᵁ V).ι ≫ X.hom) := by
  obtain ⟨W, hyW, hW⟩ := proper_generic_neighbourhood_preimage f hdim X.hom.smoothLocus
    X.hom.genericPoint_mem_smoothLocus_of_perfectField
  let V := W ⊓ Y.hom.smoothLocus
  refine ⟨V, ⟨hyW, Y.hom.genericPoint_mem_smoothLocus_of_perfectField⟩,
    smooth_open_of_le_smoothLocus Y.hom V inf_le_right, ?_⟩
  apply smooth_open_of_le_smoothLocus X.hom
  exact (f.left.preimage_mono (show V ≤ W from inf_le_left)).trans hW

/-- A finite flat target restriction stays finite flat after intersecting with another open.
Source: EGA IV, 2.4.3 and 2.1.4; base change along an open immersion. -/
theorem finite_flat_morphismRestrict_inf {A B : Scheme} (g : A ⟶ B)
    (U V : B.Opens) [IsFinite (g ∣_ U)] [Flat (g ∣_ U)] :
    IsFinite (g ∣_ (U ⊓ V)) ∧ Flat (g ∣_ (U ⊓ V)) := by
  have h := finite_flat_morphismRestrict_image g U (U.ι ⁻¹ᵁ V)
  have he : U.ι ''ᵁ (U.ι ⁻¹ᵁ V) = U ⊓ V := by
    ext x
    constructor
    · rintro ⟨y, hy, rfl⟩
      exact ⟨y.property, hy⟩
    · rintro ⟨hx, hv⟩
      exact ⟨⟨x, hx⟩, hv, rfl⟩
  rw [he] at h
  exact h

/-- Equal-dimensional proper integral complex schemes allow finite flat affine
coordinates with smooth source and target structural maps near the generic fibre.
Source: EGA IV, Théorème 6.9.1 and 8.11.1; generic smoothness over a perfect field. -/
theorem proper_generic_finite_flat_smooth_affine {X Y : Over (Spec ↧ℂ)}
    [IsIntegral X.left] [IsIntegral Y.left]
    [LocallyOfFiniteType X.hom] [LocallyOfFiniteType Y.hom]
    (f : X ⟶ Y) [IsProper f.left]
    (hdim : Order.height (genericPoint Y.left) = Order.height (genericPoint X.left)) :
    ∃ V : Y.left.Opens, genericPoint Y.left ∈ V ∧ IsAffineOpen V ∧
      IsFinite (f.left ∣_ V) ∧ Flat (f.left ∣_ V) ∧
      Smooth (V.ι ≫ Y.hom) ∧ Smooth ((f.left ⁻¹ᵁ V).ι ≫ X.hom) ∧
      IsAffineOpen (f.left ⁻¹ᵁ V) ∧ (f.left.app V).hom.Finite := by
  obtain ⟨V₀, hy₀, _, hfin₀, hflat₀⟩ := proper_finite_generic_fibre_flat_neighbourhood f.left
    (generic_fibre_finite f hdim)
  haveI : IsFinite (f.left ∣_ V₀) := hfin₀
  haveI : Flat (f.left ∣_ V₀) := hflat₀
  obtain ⟨W, hyW, hW⟩ := proper_generic_neighbourhood_preimage f hdim X.hom.smoothLocus
    X.hom.genericPoint_mem_smoothLocus_of_perfectField
  let U := (V₀ ⊓ W) ⊓ Y.hom.smoothLocus
  have hyU : genericPoint Y.left ∈ U :=
    ⟨⟨hy₀, hyW⟩, Y.hom.genericPoint_mem_smoothLocus_of_perfectField⟩
  obtain ⟨_, ⟨V, hV, rfl⟩, hyV, hVU⟩ :=
    Y.left.isBasis_affineOpens.exists_subset_of_mem_open hyU U.isOpen
  have hVU' : V ≤ U := hVU
  have hVV₀ : V ≤ V₀ := hVU'.trans (inf_le_left.trans inf_le_left)
  have hVW : V ≤ W := hVU'.trans (inf_le_left.trans inf_le_right)
  have hVsm : V ≤ Y.hom.smoothLocus := hVU'.trans inf_le_right
  obtain ⟨hfin, hflat⟩ := finite_flat_morphismRestrict_inf f.left V₀ V
  rw [inf_eq_right.mpr hVV₀] at hfin hflat
  haveI : IsFinite (f.left ∣_ V) := hfin
  obtain ⟨haff, happ⟩ := a3sv_finite_restrict_sections f.left V hV
  exact ⟨V, hyV, hV, hfin, hflat,
    smooth_open_of_le_smoothLocus Y.hom V hVsm,
    smooth_open_of_le_smoothLocus X.hom (f.left ⁻¹ᵁ V)
      ((f.left.preimage_mono hVW).trans hW), haff, happ⟩

/-- A positive-degree proper prime has smooth finite flat affine component coordinates,
with exactly its original algebraic degree at the represented source generic point.
Source: Fulton, Intersection Theory, second edition, §1.4 and Proposition 1.7. -/
theorem positive_degree_component_smooth_finite_flat_original_degree {X Y : Over (Spec ↧ℂ)}
    [LocallyOfFiniteType X.hom] [LocallyOfFiniteType Y.hom]
    (f : X ⟶ Y) [IsProper f.left] (w : X.left) (hdeg : 0 < a1p_degree f.left w) :
    ∃ h : a2r_component X w ⟶ a2r_component Y (f.left w),
      h.left ≫ cycleComponentι Y.left (f.left w) = cycleComponentι X.left w ≫ f.left ∧
      ∃ V : (a2r_component Y (f.left w)).left.Opens,
        genericPoint (a2r_component Y (f.left w)).left ∈ V ∧ IsAffineOpen V ∧
          IsFinite (h.left ∣_ V) ∧ Flat (h.left ∣_ V) ∧
          Smooth (V.ι ≫ (a2r_component Y (f.left w)).hom) ∧
          Smooth ((h.left ⁻¹ᵁ V).ι ≫ (a2r_component X w).hom) ∧
          IsAffineOpen (h.left ⁻¹ᵁ V) ∧ (h.left.app V).hom.Finite ∧
          ∃ hx : genericPoint (a2r_component X w).left ∈ h.left ⁻¹ᵁ V,
            a1p_degree (h.left ∣_ V)
              (⟨genericPoint (a2r_component X w).left, hx⟩ : (h.left ⁻¹ᵁ V).toScheme) =
              a1p_degree f.left w := by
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
  obtain ⟨V, hy, hV, hfin, hflat, hsmY, hsmX, haff, happ⟩ :=
    proper_generic_finite_flat_smooth_affine h hdim
  have hx : genericPoint (a2r_component X w).left ∈ h.left ⁻¹ᵁ V := by
    change h.left (genericPoint (a2r_component X w).left) ∈ V
    rw [component_factor_genericPoint f w h hcomm]
    exact hy
  refine ⟨h, hcomm, V, hy, hV, hfin, hflat, hsmY, hsmX, haff, happ, hx, ?_⟩
  exact (degree_morphismRestrict h.left V
    (⟨genericPoint (a2r_component X w).left, hx⟩ : (h.left ⁻¹ᵁ V).toScheme)).trans
      (component_factor_degree f w h hcomm)

end HodgeLean.Foundations.Motives
