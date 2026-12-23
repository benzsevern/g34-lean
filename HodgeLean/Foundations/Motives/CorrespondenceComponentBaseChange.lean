module

public import HodgeLean.Foundations.Motives.CorrespondenceProperGenericBaseChange
public import HodgeLean.Foundations.Motives.CorrespondenceClosedBaseChange

@[expose] public section

/-! # Cartesian squares on cycle-component subschemes
-/

noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry TopologicalSpace
open HodgeLean.RealDefs HodgeLean.Adapters
namespace HodgeLean.Foundations.Motives
set_option maxHeartbeats 400000
universe u

/-- The canonical map of an inverse-image subscheme is cartesian with its ambient morphism.
Source: Mathlib, isPullback_of_isClosedImmersion; Scheme.IdealSheafData.subschemeMap. -/
theorem ideal_comap_subscheme_isPullback {X Y : Scheme.{u}} (g : X ⟶ Y)
    (I : Y.IdealSheafData) :
    IsPullback (I.comap g).subschemeι
      (Scheme.IdealSheafData.subschemeMap (I.comap g) I g (I.le_map_comap g)) g I.subschemeι := by
  apply isPullback_of_isClosedImmersion (I.comap g).subschemeι I.subschemeι
    (Scheme.IdealSheafData.subschemeMap (I.comap g) I g (I.le_map_comap g)) g
  · exact (Scheme.IdealSheafData.subschemeMap_subschemeι (I.comap g) I g
      (I.le_map_comap g)).symm
  · rw [I.ker_subschemeι, (I.comap g).ker_subschemeι]

set_option backward.isDefEq.respectTransparency false in
/-- A map between subschemes induces a cartesian map between their inverse images in a cartesian ambient square.
Source: Mathlib, IsPullback.lift and IsPullback.of_bot. -/
theorem subscheme_base_change_square {X Y X' Y' : Scheme.{u}}
    {f : X ⟶ Y} {g : Y' ⟶ Y} {g' : X' ⟶ X} {f' : X' ⟶ Y'}
    (hs : IsPullback g' f' f g) (I : X.IdealSheafData) (J : Y.IdealSheafData)
    (h : I.subscheme ⟶ J.subscheme) (hcomm : h ≫ J.subschemeι = I.subschemeι ≫ f) :
    ∃ h' : (I.comap g').subscheme ⟶ (J.comap g).subscheme,
      h' ≫ (J.comap g).subschemeι = (I.comap g').subschemeι ≫ f' ∧
      IsPullback
        (Scheme.IdealSheafData.subschemeMap (I.comap g') I g' (I.le_map_comap g')) h' h
        (Scheme.IdealSheafData.subschemeMap (J.comap g) J g (J.le_map_comap g)) := by
  let Ip := I.comap g'
  let Jp := J.comap g
  let gI := Scheme.IdealSheafData.subschemeMap Ip I g' (I.le_map_comap g')
  let gJ := Scheme.IdealSheafData.subschemeMap Jp J g (J.le_map_comap g)
  have hI : gI ≫ I.subschemeι = Ip.subschemeι ≫ g' :=
    Scheme.IdealSheafData.subschemeMap_subschemeι Ip I g' (I.le_map_comap g')
  have hw : (Ip.subschemeι ≫ f') ≫ g = (gI ≫ h) ≫ J.subschemeι := by
    calc
      (Ip.subschemeι ≫ f') ≫ g = (Ip.subschemeι ≫ g') ≫ f := by
        simp only [Category.assoc, hs.w]
      _ = (gI ≫ I.subschemeι) ≫ f := by rw [hI]
      _ = (gI ≫ h) ≫ J.subschemeι := by simp only [Category.assoc, hcomm]
  have hJpb := ideal_comap_subscheme_isPullback g J
  let h' := hJpb.lift (Ip.subschemeι ≫ f') (gI ≫ h) hw
  have hfst : h' ≫ Jp.subschemeι = Ip.subschemeι ≫ f' := hJpb.lift_fst _ _ _
  have hsnd : h' ≫ gJ = gI ≫ h := hJpb.lift_snd _ _ _
  refine ⟨h', hfst, ?_⟩
  have hout := (ideal_comap_subscheme_isPullback g' I).flip.paste_vert hs
  have hout' : IsPullback gI (h' ≫ Jp.subschemeι) (h ≫ J.subschemeι) g := by
    rw [hfst, hcomm]
    exact hout
  exact IsPullback.of_bot hout' hsnd.symm hJpb.flip

/-- A dominant map between integral subschemes pushes the source fundamental cycle with its generic degree.
Source: Fulton, Intersection Theory, second edition, §1.4. -/
theorem pushforward_fundCycle_integral_factor {X Y : Scheme.{u}}
    (f : X ⟶ Y) [QuasiCompact f] (I : X.IdealSheafData) (J : Y.IdealSheafData)
    [IsIntegral I.subscheme] [IsIntegral J.subscheme]
    (h : I.subscheme ⟶ J.subscheme) (hcomm : h ≫ J.subschemeι = I.subschemeι ≫ f)
    (hdom : h (genericPoint I.subscheme) = genericPoint J.subscheme) :
    a1p_pushforward f (a2g_fundCycle I.subschemeι) =
      a3m_smul (a1p_degree h (genericPoint I.subscheme) : ℚ) (a2g_fundCycle J.subschemeι) := by
  classical
  have hdegree : a1p_degree f (I.subschemeι (genericPoint I.subscheme)) =
      a1p_degree h (genericPoint I.subscheme) := by
    have hd := congrArg (fun q => a1p_degree q (genericPoint I.subscheme)) hcomm
    simpa only [a1p_degree_comp, a3m_degree_closedImmersion, one_mul, mul_one] using hd.symm
  have hpoint : f (I.subschemeι (genericPoint I.subscheme)) =
      J.subschemeι (genericPoint J.subscheme) := by
    have hp := congrArg (fun q => q (genericPoint I.subscheme)) hcomm
    change J.subschemeι (h (genericPoint I.subscheme)) =
      f (I.subschemeι (genericPoint I.subscheme)) at hp
    rw [hdom] at hp
    exact hp.symm
  rw [a2g_fundCycle_of_isIntegral, a2g_fundCycle_of_isIntegral,
    a1p_pushforward_single, one_mul, hpoint, hdegree]
  exact a3i_single_eq_smul _ _

/-- A closed subscheme's embedded fundamental cycle is its identity fundamental cycle pushed into the ambient scheme.
Source: Fulton, Intersection Theory, second edition, §1.5. -/
theorem subscheme_pushforward_identity_fundCycle {X : Scheme.{u}}
    (I : X.IdealSheafData) [NoetherianSpace I.subscheme] :
    a1p_pushforward I.subschemeι (a2g_fundCycle (𝟙 I.subscheme)) =
      a2g_fundCycle I.subschemeι := by
  simpa only [Category.id_comp] using a2g_pushforward_fundCycle (𝟙 I.subscheme) I.subschemeι
    (fun z hz => a3m_degree_closedImmersion I.subschemeι z)

set_option backward.isDefEq.respectTransparency false in
set_option backward.isDefEq.respectTransparency.types false in
/-- Flat base change commutes with proper pushforward on an integral subscheme whose image-component map is generically finite.
Source: Fulton, Intersection Theory, second edition, Proposition 1.7. -/
theorem generically_finite_flat_base_change_subscheme
    {X Y X' Y' : Over (Spec ↧ℂ)}
    [LocallyOfFiniteType X.hom] [QuasiCompact X.hom]
    [LocallyOfFiniteType Y.hom] [QuasiCompact Y.hom]
    [LocallyOfFiniteType X'.hom] [QuasiCompact X'.hom]
    [LocallyOfFiniteType Y'.hom] [QuasiCompact Y'.hom]
    (f : X ⟶ Y) (g : Y' ⟶ Y) (g' : X' ⟶ X) (f' : X' ⟶ Y')
    [IsProper f.left] [IsProper f'.left] [Flat g.left]
    (hs : IsPullback g'.left f'.left f.left g.left)
    (I : X.left.IdealSheafData) (J : Y.left.IdealSheafData)
    [IsIntegral I.subscheme] [IsIntegral J.subscheme]
    (h : I.subscheme ⟶ J.subscheme) (hcomm : h ≫ J.subschemeι = I.subschemeι ≫ f.left)
    (hdom : h (genericPoint I.subscheme) = genericPoint J.subscheme)
    (hf : (h ⁻¹' {genericPoint J.subscheme}).Finite) :
    ccm3_flatPullback g.left (a1p_pushforward f.left (a2g_fundCycle I.subschemeι)) =
      a1p_pushforward f'.left (ccm3_flatPullback g'.left (a2g_fundCycle I.subschemeι)) := by
  haveI : Flat g'.left := MorphismProperty.of_isPullback hs.flip (inferInstance : Flat g.left)
  haveI : IsLocallyNoetherian Y.left := LocallyOfFiniteType.isLocallyNoetherian Y.hom
  haveI : IsLocallyNoetherian X'.left := LocallyOfFiniteType.isLocallyNoetherian X'.hom
  haveI : IsLocallyNoetherian Y'.left := LocallyOfFiniteType.isLocallyNoetherian Y'.hom
  haveI : CompactSpace X'.left := QuasiCompact.compactSpace_of_compactSpace X'.hom
  haveI : CompactSpace Y'.left := QuasiCompact.compactSpace_of_compactSpace Y'.hom
  haveI : IsNoetherian X'.left := ⟨⟩
  haveI : IsNoetherian Y'.left := ⟨⟩
  let Ip := I.comap g'.left
  let Jp := J.comap g.left
  let gI := Scheme.IdealSheafData.subschemeMap Ip I g'.left (I.le_map_comap g'.left)
  let gJ := Scheme.IdealSheafData.subschemeMap Jp J g.left (J.le_map_comap g.left)
  haveI : NoetherianSpace Ip.subscheme := a2g_subscheme_noetherianSpace Ip
  haveI : NoetherianSpace Jp.subscheme := a2g_subscheme_noetherianSpace Jp
  haveI : IsLocallyNoetherian J.subscheme := LocallyOfFiniteType.isLocallyNoetherian J.subschemeι
  haveI : IsLocallyNoetherian Jp.subscheme := LocallyOfFiniteType.isLocallyNoetherian Jp.subschemeι
  haveI : IsProper (I.subschemeι ≫ f.left) := inferInstance
  haveI : IsProper (h ≫ J.subschemeι) := hcomm ▸ inferInstance
  haveI : IsProper h := IsProper.of_comp h J.subschemeι
  obtain ⟨h', h'comm, hsq⟩ := subscheme_base_change_square hs I J h hcomm
  haveI : IsProper h' := MorphismProperty.of_isPullback hsq (inferInstance : IsProper h)
  haveI : Flat gJ := MorphismProperty.of_isPullback (ideal_comap_subscheme_isPullback g.left J)
    (inferInstance : Flat g.left)
  have hcycle := proper_flat_base_change_fundCycle_generically_finite h gJ gI h' hsq hdom hf
  rw [pushforward_fundCycle_integral_factor f.left I J h hcomm hdom,
    IntersectionProductTrans_flatPullback_smul,
    IntersectionProductScaf_flatPullback_fundCycle g J,
    IntersectionProductScaf_flatPullback_fundCycle g' I,
    ← subscheme_pushforward_identity_fundCycle Ip,
    ← subscheme_pushforward_identity_fundCycle Jp,
    ← a1p_pushforward_comp, a2r_pushforward_congr h'comm.symm,
    a1p_pushforward_comp, hcycle, a3i_pushforward_smul]

/-- Restriction to a prime cycle and its image maps the source generic point to the image generic point.
Source: Fulton, Intersection Theory, second edition, §1.4. -/
theorem component_map_genericPoint {X Y : Scheme.{u}} (f : X ⟶ Y) (w : X)
    (h : cycleComponent X w ⟶ cycleComponent Y (f w))
    (hcomm : h ≫ cycleComponentι Y (f w) = cycleComponentι X w ≫ f) :
    h (genericPoint (cycleComponent X w)) = genericPoint (cycleComponent Y (f w)) := by
  apply (cycleComponentι Y (f w)).isEmbedding.injective
  change (h ≫ cycleComponentι Y (f w)) (genericPoint (cycleComponent X w)) = _
  rw [hcomm, Scheme.Hom.comp_apply, a2r_cycleComponentι_genericPoint,
    a2r_cycleComponentι_genericPoint]

end HodgeLean.Foundations.Motives
