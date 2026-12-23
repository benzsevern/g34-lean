module

public import HodgeLean.Foundations.Motives.CorrespondenceDescent
public import HodgeLean.Adapters.IntersectionProductScaf
public import HodgeLean.Adapters.IntersectionProductTransPullback

@[expose] public section

/-! # Flat base change along closed immersions
-/

noncomputable section
open CategoryTheory AlgebraicGeometry AlgebraicGeometry.ComplexPoint TopologicalSpace
open HodgeLean.RealDefs HodgeLean.Adapters
namespace HodgeLean.Foundations.Motives
set_option maxHeartbeats 400000

/-- Transporting an ideal through a cartesian closed-immersion square commutes with inverse image.
Source: Mathlib, IsPullback.paste_horiz; Scheme.IdealSheafData.subschemeMap. -/
theorem ideal_closed_base_change {Z' X' Z X : Scheme}
    (i' : Z' ⟶ X') (g' : Z' ⟶ Z) (g : X' ⟶ X) (i : Z ⟶ X)
    [IsClosedImmersion i] (h : IsPullback i' g' g i) (I : Z.IdealSheafData) :
    (I.map i).comap g = (I.comap g').map i' := by
  let J := I.comap g'
  let t := Scheme.IdealSheafData.subschemeMap J I g' (I.le_map_comap g')
  have hJ : IsPullback J.subschemeι t g' I.subschemeι :=
    isPullback_of_isClosedImmersion J.subschemeι I.subschemeι t g'
      (Scheme.IdealSheafData.subschemeMap_subschemeι J I g' (I.le_map_comap g')).symm
      (by rw [I.ker_subschemeι, J.ker_subschemeι])
  have hk := a2g_ker_of_isPullback (hJ.paste_horiz h)
  change (I.comap g').map i' = (I.map i).comap g at hk
  exact hk.symm

/-- Pushing a closed subscheme's fundamental cycle along a closed immersion preserves its multiplicities. -/
theorem closed_pushforward_fundCycle_map {Z X : Scheme} [IsNoetherian Z]
    (i : Z ⟶ X) [IsClosedImmersion i] (I : Z.IdealSheafData) :
    a1p_pushforward i (a2g_fundCycle I.subschemeι) = a2g_fundCycle (I.map i).subschemeι := by
  letI : NoetherianSpace I.subscheme := a2g_subscheme_noetherianSpace I
  rw [a2g_pushforward_fundCycle I.subschemeι i
    (fun z _ => a3m_degree_closedImmersion i (I.subschemeι z))]
  exact (a2g_fundCycle_map i I).symm

/-- Closed-immersion pushforward commutes with flat inverse image on fundamental cycles.
Source: Fulton, Intersection Theory, second edition, Proposition 1.7. -/
theorem closed_flat_base_change_fundCycle
    {Z' X' Z X : Over (Spec ↧ℂ)}
    [LocallyOfFiniteType Z'.hom] [QuasiCompact Z'.hom]
    [LocallyOfFiniteType X'.hom] [QuasiCompact X'.hom]
    [LocallyOfFiniteType Z.hom] [QuasiCompact Z.hom]
    [LocallyOfFiniteType X.hom] [QuasiCompact X.hom]
    (i' : Z' ⟶ X') (g' : Z' ⟶ Z) (g : X' ⟶ X) (i : Z ⟶ X)
    [IsClosedImmersion i.left] [Flat g.left]
    (h : IsPullback i'.left g'.left g.left i.left) (I : Z.left.IdealSheafData) :
    ccm3_flatPullback g.left (a1p_pushforward i.left (a2g_fundCycle I.subschemeι)) =
      a1p_pushforward i'.left (ccm3_flatPullback g'.left (a2g_fundCycle I.subschemeι)) := by
  letI : CompactSpace Z.left := QuasiCompact.compactSpace_of_compactSpace Z.hom
  letI : IsNoetherian Z.left := ⟨⟩
  letI : CompactSpace Z'.left := QuasiCompact.compactSpace_of_compactSpace Z'.hom
  letI : IsNoetherian Z'.left := ⟨⟩
  haveI : IsClosedImmersion i'.left := MorphismProperty.of_isPullback h.flip
    (inferInstance : IsClosedImmersion i.left)
  haveI : Flat g'.left := MorphismProperty.of_isPullback h (inferInstance : Flat g.left)
  rw [closed_pushforward_fundCycle_map i.left I,
    IntersectionProductScaf_flatPullback_fundCycle g (I.map i.left),
    IntersectionProductScaf_flatPullback_fundCycle g' I,
    closed_pushforward_fundCycle_map i'.left (I.comap g'.left),
    ideal_closed_base_change i'.left g'.left g.left i.left h I]

/-- Closed-immersion pushforward commutes with flat inverse image on every rational cycle.
Source: Fulton, Intersection Theory, second edition, Proposition 1.7. -/
theorem closed_flat_base_change_cycles
    {Z' X' Z X : Over (Spec ↧ℂ)}
    [LocallyOfFiniteType Z'.hom] [QuasiCompact Z'.hom]
    [LocallyOfFiniteType X'.hom] [QuasiCompact X'.hom]
    [LocallyOfFiniteType Z.hom] [QuasiCompact Z.hom]
    [LocallyOfFiniteType X.hom] [QuasiCompact X.hom]
    (i' : Z' ⟶ X') (g' : Z' ⟶ Z) (g : X' ⟶ X) (i : Z ⟶ X)
    [IsClosedImmersion i.left] [Flat g.left]
    (h : IsPullback i'.left g'.left g.left i.left) (a : AlgebraicCycle Z.left ℚ) :
    ccm3_flatPullback g.left (a1p_pushforward i.left a) =
      a1p_pushforward i'.left (ccm3_flatPullback g'.left a) := by
  classical
  haveI : Flat g'.left := MorphismProperty.of_isPullback h (inferInstance : Flat g.left)
  let L := (IntersectionProductTrans_flatPullbackHom g).comp (cyclePushHom i.left)
  let R := (cyclePushHom i'.left).comp (IntersectionProductTrans_flatPullbackHom g')
  have hpoint (z : Z.left) :
      L (Function.locallyFinsuppWithin.single z (1 : ℚ)) =
        R (Function.locallyFinsuppWithin.single z (1 : ℚ)) := by
    have he := closed_flat_base_change_fundCycle i' g' g i h (ccm3_primeIdeal Z.left z)
    change ccm3_flatPullback g.left
        (a1p_pushforward i.left (Function.locallyFinsuppWithin.single z (1 : ℚ))) =
      a1p_pushforward i'.left
        (ccm3_flatPullback g'.left (Function.locallyFinsuppWithin.single z (1 : ℚ)))
    simpa only [a2g_fundCycle_of_isIntegral, a2g_primeIdeal_genericPoint] using he
  let s := a.finite_support.toFinset
  have hs : ∀ z ∉ s, a z = 0 := by
    intro z hz
    by_contra hn
    exact hz (a.finite_support.mem_toFinset.mpr hn)
  have hd := a3m_eq_sum_single a s hs
  have hl : L a = ∑ z ∈ s, L (a3m_smul (a z) (Function.locallyFinsuppWithin.single z 1)) :=
    (congrArg L hd).trans (map_sum L _ _)
  have hr : R a = ∑ z ∈ s, R (a3m_smul (a z) (Function.locallyFinsuppWithin.single z 1)) :=
    (congrArg R hd).trans (map_sum R _ _)
  change L a = R a
  rw [hl, hr]
  apply Finset.sum_congr rfl
  intro z hz
  change ccm3_flatPullback g.left
      (a1p_pushforward i.left (a3m_smul (a z) (Function.locallyFinsuppWithin.single z 1))) =
    a1p_pushforward i'.left
      (ccm3_flatPullback g'.left (a3m_smul (a z) (Function.locallyFinsuppWithin.single z 1)))
  rw [a3i_pushforward_smul, IntersectionProductTrans_flatPullback_smul,
    IntersectionProductTrans_flatPullback_smul, a3i_pushforward_smul]
  exact congrArg (a3m_smul (a z)) (hpoint z)

end HodgeLean.Foundations.Motives
