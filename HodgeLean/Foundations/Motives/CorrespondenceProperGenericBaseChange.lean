module

public import HodgeLean.Foundations.Motives.CorrespondenceOpenCycles

@[expose] public section

/-! # Proper base change over the original generic point
-/

noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry TopologicalSpace
open HodgeLean.RealDefs HodgeLean.Adapters
namespace HodgeLean.Foundations.Motives
set_option maxHeartbeats 400000
universe u

set_option backward.isDefEq.respectTransparency false in
set_option backward.isDefEq.respectTransparency.types false in
/-- Over the original generic point, proper generically finite base change retains the generic degree in every fundamental-cycle coefficient.
Source: Fulton, Intersection Theory, second edition, Proposition 1.7. -/
theorem proper_base_change_fundCycle_coefficient_over_generic
    {X Y X' Y' : Scheme.{u}} [IsIntegral X] [IsIntegral Y] [IsLocallyNoetherian Y]
    [NoetherianSpace X'] [NoetherianSpace Y'] [IsLocallyNoetherian Y']
    (f : X ⟶ Y) (g : Y' ⟶ Y) (g' : X' ⟶ X) (f' : X' ⟶ Y')
    [IsProper f] [QuasiCompact f'] (hs : IsPullback g' f' f g)
    (hdom : f (genericPoint X) = genericPoint Y)
    (hf : (f ⁻¹' {genericPoint Y}).Finite) (y' : Y') (hgy : g y' = genericPoint Y) :
    a1p_pushforward f' (a2g_fundCycle (𝟙 X')) y' =
      (a1p_degree f (genericPoint X) : ℚ) * a2g_fundCycle (𝟙 Y') y' := by
  obtain ⟨V, hyV, hV, hfin, hflat⟩ := proper_finite_generic_fibre_flat_neighbourhood f hf
  haveI : IsFinite (f ∣_ V) := hfin
  haveI : Flat (f ∣_ V) := hflat
  haveI : Nonempty V := ⟨⟨genericPoint Y, hyV⟩⟩
  have hxV : genericPoint X ∈ f ⁻¹ᵁ V := by
    change f (genericPoint X) ∈ V
    rwa [hdom]
  haveI : Nonempty (f ⁻¹ᵁ V) := ⟨⟨genericPoint X, hxV⟩⟩
  have hgyV : y' ∈ g ⁻¹ᵁ V := by change g y' ∈ V; rwa [hgy]
  obtain ⟨B, hBaff, hyB, hBsub⟩ := exists_isAffineOpen_mem_and_subset hgyV
  have hB : B ≤ g ⁻¹ᵁ V := hBsub
  haveI : IsAffine V.toScheme := hV
  haveI : IsAffine B.toScheme := hBaff
  haveI : IsLocallyNoetherian V.toScheme := isLocallyNoetherian_of_isOpenImmersion V.ι
  haveI : IsLocallyNoetherian B.toScheme := isLocallyNoetherian_of_isOpenImmersion B.ι
  haveI : NoetherianSpace B.toScheme := B.ι.isEmbedding.isInducing.noetherianSpace
  haveI : NoetherianSpace (f' ⁻¹ᵁ B).toScheme :=
    (f' ⁻¹ᵁ B).ι.isEmbedding.isInducing.noetherianSpace
  have hsq := isPullback_morphismRestrict_base_open hs V B hB
  have hcycle := finite_flat_base_change_fundCycle (f ∣_ V) (g.resLE V B hB)
    (g'.resLE (f ⁻¹ᵁ V) (f' ⁻¹ᵁ B) (cartesian_base_open_le hs V B hB)) (f' ∣_ B) hsq
  have he := congrArg (fun c : AlgebraicCycle B.toScheme ℚ => c (⟨y', hyB⟩ : B.toScheme)) hcycle
  rw [a3m_smul_apply, generic_degree_morphismRestrict] at he
  rw [pushforward_fundCycle_morphismRestrict_apply f' B y' hyB,
    fundCycle_open_apply B.ι (⟨y', hyB⟩ : B.toScheme)] at he
  exact he

/-- Proper dominant generically finite maps retain their degree on fundamental cycles after flat base change.
Source: Fulton, Intersection Theory, second edition, Proposition 1.7. -/
theorem proper_flat_base_change_fundCycle_generically_finite
    {X Y X' Y' : Scheme.{u}} [IsIntegral X] [IsIntegral Y] [IsLocallyNoetherian Y]
    [NoetherianSpace X'] [NoetherianSpace Y'] [IsLocallyNoetherian Y']
    (f : X ⟶ Y) (g : Y' ⟶ Y) (g' : X' ⟶ X) (f' : X' ⟶ Y')
    [IsProper f] [Flat g] [QuasiCompact f'] (hs : IsPullback g' f' f g)
    (hdom : f (genericPoint X) = genericPoint Y)
    (hf : (f ⁻¹' {genericPoint Y}).Finite) :
    a1p_pushforward f' (a2g_fundCycle (𝟙 X')) =
      a3m_smul (a1p_degree f (genericPoint X) : ℚ) (a2g_fundCycle (𝟙 Y')) := by
  classical
  haveI : Flat g' := MorphismProperty.of_isPullback hs.flip (inferInstance : Flat g)
  ext y'
  rw [a3m_smul_apply]
  by_cases hgy : g y' = genericPoint Y
  · exact proper_base_change_fundCycle_coefficient_over_generic f g g' f' hs hdom hf y' hgy
  · have hy' : y' ∉ genericPoints Y' := by
      intro h
      have hη := flat_image_mem_genericPoints g y' h
      exact hgy (by simpa only [genericPoints_eq_singleton, Set.mem_singleton_iff] using hη)
    have he := IntersectionProductScaf_fundCycle_apply_embedded (𝟙 Y')
      Function.injective_id (a2g_finite_genericPoints Y') y'
    change a2g_fundCycle (𝟙 Y') y' = _ at he
    rw [ite_eq_right hy'] at he
    have hzero : a1p_pushforward f' (a2g_fundCycle (𝟙 X')) y' = 0 := by
      by_contra hn
      obtain ⟨x', hfx, hcx⟩ :=
        a2r_exists_of_pushforward_ne_zero f' (a2g_fundCycle (𝟙 X')) y' hn
      have hx' : x' ∈ genericPoints X' := by
        by_contra hx'
        have hc := IntersectionProductScaf_fundCycle_apply_embedded (𝟙 X')
          Function.injective_id (a2g_finite_genericPoints X') x'
        change a2g_fundCycle (𝟙 X') x' = _ at hc
        rw [ite_eq_right hx'] at hc
        exact hcx hc
      have hη := flat_image_mem_genericPoints g' x' hx'
      have hgη : g' x' = genericPoint X := by
        simpa only [genericPoints_eq_singleton, Set.mem_singleton_iff] using hη
      have hpoint := congrArg (fun q => q x') hs.w
      change f (g' x') = g (f' x') at hpoint
      rw [hgη, hdom, hfx] at hpoint
      exact hgy hpoint.symm
    rw [hzero, he, mul_zero]

end HodgeLean.Foundations.Motives
