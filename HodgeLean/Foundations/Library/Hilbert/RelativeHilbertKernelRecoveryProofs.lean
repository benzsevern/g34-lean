module
-- shake: keep-all

public import HodgeLean.Foundations.Library.Hilbert.QuotKernelRecovery
public import HodgeLean.Foundations.Library.Hilbert.RelativeHilbertSectionQuotientDefs
import HodgeLean.Ported.Hironaka.Scheme.BlowUp.GlueIdealSheaf

@[expose] public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open HodgeLean.Foundations.Algebraic

namespace HodgeLean.Foundations.Library.Hilbert

theorem quotIso_of_pushforward_of_kernel_generated_aux {Y T : Scheme.{0}} (p : Y ⟶ T)
    {M F F' : Y.Modules} (q : M ⟶ F) (q' : M ⟶ F') [Epi q] [Epi q']
    (hgen : Epi ((Scheme.Modules.pullbackPushforwardAdjunction p).counit.app (kernel q)))
    (hgen' : Epi ((Scheme.Modules.pullbackPushforwardAdjunction p).counit.app (kernel q')))
    (degreeCompat : f5sheaf_QuotIso ((Scheme.Modules.pushforward p).map q)
      ((Scheme.Modules.pushforward p).map q')) :
    f5sheaf_QuotIso q q' := by
  let R := Scheme.Modules.pushforward p
  let L := Scheme.Modules.pullback p
  let adj := Scheme.Modules.pullbackPushforwardAdjunction p
  obtain ⟨e, he⟩ := degreeCompat
  change R.map q ≫ e.hom = R.map q' at he
  have hsq : R.map q ≫ e.hom = (Iso.refl (R.obj M)).hom ≫ R.map q' := by
    rw [Iso.refl_hom, Category.id_comp, he]
  let k := kernel.mapIso (R.map q) (R.map q') (Iso.refl _) e hsq
  let a := PreservesKernel.iso R q ≪≫ k ≪≫ (PreservesKernel.iso R q').symm
  have ha : a.hom ≫ R.map (kernel.ι q') = R.map (kernel.ι q) := by
    simp only [a, k, Iso.trans_hom, Iso.symm_hom, Category.assoc,
      PreservesKernel.iso_inv_ι, kernel.mapIso_hom, kernel.lift_ι,
      Iso.refl_hom, Category.comp_id, PreservesKernel.iso_hom, kernelComparison_comp_ι]
  let ev := adj.counit.app (kernel q) ≫ kernel.ι q
  let ev' := adj.counit.app (kernel q') ≫ kernel.ι q'
  have hw : (L.mapIso a).hom ≫ ev' = ev ≫ (Iso.refl M).hom := by
    change L.map a.hom ≫ adj.counit.app (kernel q') ≫ kernel.ι q' =
      (adj.counit.app (kernel q) ≫ kernel.ι q) ≫ 𝟙 M
    have hι : L.map (R.map (kernel.ι q)) ≫ adj.counit.app M =
        adj.counit.app (kernel q) ≫ kernel.ι q :=
      adj.counit.naturality (kernel.ι q)
    have hι' : L.map (R.map (kernel.ι q')) ≫ adj.counit.app M =
        adj.counit.app (kernel q') ≫ kernel.ι q' :=
      adj.counit.naturality (kernel.ι q')
    rw [Category.comp_id, ← hι', ← Category.assoc, ← L.map_comp, ha, hι]
  have hquot : f5sheaf_QuotIso (cokernel.π ev) (cokernel.π ev') := by
    refine ⟨cokernel.mapIso ev ev' (L.mapIso a) (Iso.refl M) hw.symm, ?_⟩
    simp only [cokernel.mapIso_hom, cokernel.π_desc, Iso.refl_hom, Category.id_comp]
  exact (quotRecoverOfKernelCounit p q hgen).symm.trans
    (hquot.trans (quotRecoverOfKernelCounit p q' hgen'))

#print axioms quotIso_of_pushforward_of_kernel_generated_aux

open Scheme.Modules in
private theorem openUnit_app_isIso {X Y : Scheme.{0}} (u : X ⟶ Y) [IsOpenImmersion u]
    (N : Y.Modules) (W : Y.Opens) (hW : W ≤ u.opensRange) :
    IsIso (((restrictAdjunction u).unit.app N).app W) := by
  have h : u ''ᵁ (u ⁻¹ᵁ W) = W := by
    rw [u.image_preimage_eq_opensRange_inf, inf_eq_right.mpr hW]
  rw [restrictAdjunction_unit_app_app u N W]
  have he : homOfLE (u.image_preimage_le W) = eqToHom h := Subsingleton.elim _ _
  rw [he, eqToHom_op]
  exact (N.presheaf.mapIso (eqToIso (congrArg Opposite.op h.symm))).isIso_hom

open Scheme.Modules in
private theorem restrict_unit_quotIso {X Y U V : Scheme.{0}}
    {f : X ⟶ Y} {g : V ⟶ U} {u : U ⟶ Y} {v : V ⟶ X}
    [IsOpenImmersion u] [IsOpenImmersion v] (sq : IsPullback g v u f) (M : Y.Modules) :
    f5sheaf_QuotIso ((restrictFunctor u).map ((pullbackPushforwardAdjunction f).unit.app M))
      ((pullbackPushforwardAdjunction g).unit.app (M.restrict u)) := by
  let au := restrictAdjunction u
  let av := restrictAdjunction v
  let af := pullbackPushforwardAdjunction f
  let ag := pullbackPushforwardAdjunction g
  let A := au.comp ag
  let B := af.comp av
  let e := pushforwardComp g u ≪≫ pushforwardCongr sq.w ≪≫ (pushforwardComp v f).symm
  let l := (conjugateIsoEquiv A B).symm e
  let G := restrictFunctor u
  let a := G.map (au.unit.app M)
  let b := G.map ((pushforward f).map (av.unit.app ((Scheme.Modules.pullback f).obj M)))
  haveI : IsIso b := by
    apply Scheme.Modules.Hom.isIso_iff_isIso_app.mpr
    intro W
    change IsIso ((av.unit.app ((Scheme.Modules.pullback f).obj M)).app (f ⁻¹ᵁ (u ''ᵁ W)))
    apply openUnit_app_isIso
    rw [← IsOpenImmersion.image_preimage_eq_preimage_image_of_isPullback sq]
    exact v.image_le_opensRange _
  have hc := congrArg G.map (unit_conjugateEquiv_symm A B e.hom M)
  rw [Adjunction.comp_unit_app, Adjunction.comp_unit_app] at hc
  simp only [Functor.map_comp] at hc
  change a ≫ G.map ((pushforward u).map (ag.unit.app (M.restrict u))) ≫
      G.map (e.hom.app _) =
    G.map (af.unit.app M) ≫ b ≫ G.map ((pushforward f).map
      ((pushforward v).map (l.hom.app M))) at hc
  have hd := (au.counit.naturality (ag.unit.app (M.restrict u))).symm
  change au.counit.app (M.restrict u) ≫ ag.unit.app (M.restrict u) =
    G.map ((pushforward u).map (ag.unit.app (M.restrict u))) ≫ au.counit.app _ at hd
  have ha : a ≫ au.counit.app (M.restrict u) = 𝟙 _ := au.left_triangle_components M
  let L := asIso (au.counit.app ((pushforward g).obj ((Scheme.Modules.pullback g).obj (M.restrict u))))
  let E := G.mapIso (e.app ((Scheme.Modules.pullback g).obj (M.restrict u)))
  let K := G.mapIso ((pushforward f).mapIso ((pushforward v).mapIso (l.app M)))
  refine ⟨asIso b ≪≫ K ≪≫ E.symm ≪≫ L, ?_⟩
  rw [Iso.trans_hom, Iso.trans_hom, Iso.trans_hom]
  change G.map (af.unit.app M) ≫ b ≫ K.hom ≫ E.inv ≫ L.hom = _
  calc
    _ = (G.map (af.unit.app M) ≫ b ≫ K.hom) ≫ E.inv ≫ L.hom := by
      simp only [Category.assoc]
    _ = (a ≫ G.map ((pushforward u).map (ag.unit.app (M.restrict u))) ≫ E.hom) ≫
        E.inv ≫ L.hom :=
      congrArg (fun k => k ≫ E.inv ≫ L.hom) hc.symm
    _ = a ≫ G.map ((pushforward u).map (ag.unit.app (M.restrict u))) ≫ L.hom := by
      simp only [Category.assoc, Iso.hom_inv_id_assoc]
    _ = _ := by
      change a ≫ G.map ((pushforward u).map (ag.unit.app (M.restrict u))) ≫
        au.counit.app _ = _
      rw [← hd, ← Category.assoc, ha, Category.id_comp]

open Scheme.Modules in
private theorem unit_of_trivialization {X Y : Scheme.{0}} (f : X ⟶ Y)
    {N : Y.Modules} (e : N ≅ SheafOfModules.unit Y.ringCatSheaf) :
    f5sheaf_QuotIso (e.inv ≫ (pullbackPushforwardAdjunction f).unit.app N)
      (SheafOfModules.unitToPushforwardObjUnit f.toRingCatSheafHom) := by
  let P := Scheme.Modules.pullback f
  let R := pushforward f
  let adj := pullbackPushforwardAdjunction f
  haveI : IsIso (f5sheaf_pullbackUnit f) :=
    inferInstanceAs (IsIso (SheafOfModules.pullbackObjUnitToUnit f.toRingCatSheafHom))
  refine ⟨R.mapIso (P.mapIso e ≪≫ asIso (f5sheaf_pullbackUnit f)), ?_⟩
  change (e.inv ≫ adj.unit.app N) ≫ R.map (P.map e.hom ≫ f5sheaf_pullbackUnit f) = _
  let O := SheafOfModules.unit Y.ringCatSheaf
  let η := adj.unit.app N
  let ηO := adj.unit.app O
  let α := R.map (P.map e.hom)
  let β := R.map (f5sheaf_pullbackUnit f)
  have hn : η ≫ α = e.hom ≫ ηO := (adj.unit.naturality e.hom).symm
  have ht : (e.inv ≫ η) ≫ α = ηO :=
    (Category.assoc e.inv η α).trans <|
      (congrArg (fun k => e.inv ≫ k) hn).trans <|
      (Category.assoc e.inv e.hom ηO).symm.trans <|
      (congrArg (fun k => k ≫ ηO) e.inv_hom_id).trans (Category.id_comp ηO)
  have hu : ηO ≫ β = SheafOfModules.unitToPushforwardObjUnit f.toRingCatSheafHom :=
    f5sheaf_homEquiv_pullbackUnit f
  have hm : R.map (P.map e.hom ≫ f5sheaf_pullbackUnit f) = α ≫ β := R.map_comp _ _
  exact (congrArg (fun k => (e.inv ≫ η) ≫ k) hm).trans <|
    (Category.assoc (e.inv ≫ η) α β).symm.trans <|
    (congrArg (fun k => k ≫ β) ht).trans hu

private theorem ker_eq_of_unit_quotIso {X X' Y : Scheme.{0}} (f : X ⟶ Y) (g : X' ⟶ Y)
    [QuasiCompact f] [QuasiCompact g]
    (compat : f5sheaf_QuotIso (SheafOfModules.unitToPushforwardObjUnit f.toRingCatSheafHom)
      (SheafOfModules.unitToPushforwardObjUnit g.toRingCatSheafHom)) :
    f.ker = g.ker := by
  apply Scheme.IdealSheafData.ext
  funext U
  rw [Scheme.Hom.ker_apply, Scheme.Hom.ker_apply]
  ext r
  change f.app U.val r = 0 ↔ g.app U.val r = 0
  obtain ⟨e, he⟩ := compat
  have h := ConcreteCategory.congr_hom (congrArg (fun k => Scheme.Modules.Hom.app k U.val) he) r
  change e.hom.app U.val (f.app U.val r) = g.app U.val r at h
  rw [← h]
  have hinv := congrArg (fun k => Scheme.Modules.Hom.app k U.val) e.hom_inv_id
  change e.hom.app U.val ≫ e.inv.app U.val = 𝟙 _ at hinv
  have hleft : Function.LeftInverse (e.inv.app U.val).hom (e.hom.app U.val).hom :=
    ConcreteCategory.congr_hom hinv
  exact (map_eq_zero_iff (e.hom.app U.val).hom hleft.injective).symm

theorem ideal_eq_of_lineRestriction_quotIso_aux {Y : Scheme.{0}} (I J : Y.IdealSheafData)
    (M : Y.Modules) (hM : f5_IsLocallyFreeOfRank 1 M)
    (compat : f5sheaf_QuotIso
      ((Scheme.Modules.pullbackPushforwardAdjunction I.subschemeι).unit.app M)
      ((Scheme.Modules.pullbackPushforwardAdjunction J.subschemeι).unit.app M)) :
    I = J := by
  classical
  choose U hx ht using hM
  have hcover : TopologicalSpace.IsOpenCover U := by
    rw [TopologicalSpace.IsOpenCover, eq_top_iff]
    intro x _
    exact TopologicalSpace.Opens.mem_iSup.mpr ⟨x, hx x⟩
  refine Scheme.IdealSheafData.ext_of_openCover (Y.openCoverOfIsOpenCover U hcover) fun x => ?_
  let u := (U x).ι
  change I.comap u = J.comap u
  let f := pullback.fst u I.subschemeι
  let g := pullback.fst u J.subschemeι
  have hf : IsPullback f (pullback.snd u I.subschemeι) u I.subschemeι :=
    IsPullback.of_hasPullback _ _
  have hg : IsPullback g (pullback.snd u J.subschemeι) u J.subschemeι :=
    IsPullback.of_hasPullback _ _
  have hlocal := (restrict_unit_quotIso hf M).symm.trans
    ((compat.map (Scheme.Modules.restrictFunctor u)).trans (restrict_unit_quotIso hg M))
  let e := (ht x).some ≪≫
    coproductUniqueIso (fun _ : Fin 1 => SheafOfModules.unit (U x).toScheme.ringCatSheaf)
  have he := (unit_of_trivialization f e).symm.trans
    ((hlocal.comp_left e.inv).trans (unit_of_trivialization g e))
  rw [← I.ker_subschemeι, ← J.ker_subschemeι, ← Scheme.IdealSheafData.ker_fst_of_isClosedImmersion,
    ← Scheme.IdealSheafData.ker_fst_of_isClosedImmersion]
  exact ker_eq_of_unit_quotIso f g he

#print axioms ideal_eq_of_lineRestriction_quotIso_aux

end HodgeLean.Foundations.Library.Hilbert
