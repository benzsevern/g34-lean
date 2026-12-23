module
-- shake: keep-all

public import HodgeLean.Foundations.Library.Hilbert.FixedHilbertFamilyDefs
public import HodgeLean.Foundations.Algebraic.GrassmannianSheafQuot
import Mathlib.Topology.Sheaves.LocallySurjective
import HodgeLean.Foundations.Library.AlgebraicGeometry.ConormalComparisonMap
import HodgeLean.Foundations.Library.AlgebraicGeometry.ConormalPushoutKernel
import HodgeLean.Foundations.Program.SchoenCycleC2IdealModuleSectionsHelpers

@[expose] public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite
open HodgeLean.Foundations.Algebraic
open HodgeLean.Foundations.Curves.Picard.Families (Product productMap ideal_parameter_square ideal_pullback_comp)

namespace HodgeLean.Foundations.Library.Hilbert

theorem fixedHilbertFamily_comap_aux {X T U : Over (Spec ↧ℂ)} {twist : ℕ → X.left.Modules}
    {P : Polynomial ℚ} {I : (Product X T).IdealSheafData} (f : U ⟶ T)
    (h : IsFixedHilbertFamily X T twist P I) :
    IsFixedHilbertFamily X U twist P (I.comap (productMap X f)) := by
  rcases h with ⟨hflat, hfp, hqc, hqs, hpoly⟩
  have square := ideal_parameter_square X f I
  refine ⟨MorphismProperty.of_isPullback (P := @Flat) square hflat,
    MorphismProperty.of_isPullback (P := @LocallyOfFinitePresentation) square hfp,
    MorphismProperty.of_isPullback (P := @QuasiCompact) square hqc,
    MorphismProperty.of_isPullback (P := @QuasiSeparated) square hqs, ?_⟩
  intro K _ _ s t
  have hfiber := ideal_pullback_comp X t f I
  have htest := hpoly K s (t ≫ f)
  dsimp only at htest ⊢
  rw [hfiber] at htest
  exact htest

theorem closedSubschemeStructureMap_epi_aux {X : Scheme.{0}} (I : X.IdealSheafData) :
    Epi (closedSubschemeStructureMap I) := by
  let F := SheafOfModules.toSheaf X.ringCatSheaf
  let q := F.map (closedSubschemeStructureMap I)
  have hq : Epi q := by
    apply (TopCat.Sheaf.isLocallySurjective_iff_epi q).mp
    apply (TopCat.Presheaf.isLocallySurjective_iff q.hom).mpr
    intro U t x hx
    obtain ⟨_, ⟨V, hV, rfl⟩, hxV, hVU⟩ :=
      X.isBasis_affineOpens.exists_subset_of_mem_open hx U.isOpen
    refine ⟨V, hVU, ?_, hxV⟩
    exact I.subschemeι.app_surjective V hV _
  exact F.epi_of_epi_map hq

open AlgebraicGeometry.Conormal
open HodgeLean.Foundations.Program
  (s2e_idealModule_sections_equiv s2e_idealModule_sections_equiv_coe)

private theorem chartKernelExtension
    {Z Z' X Y : Scheme.{0}} {i : Z ⟶ X} {j : Z' ⟶ Y}
    [IsClosedImmersion i] {f : Y ⟶ X} {g : Z' ⟶ Z}
    (sq : IsPullback g j i f) {U : X.Opens} {V : Y.Opens}
    (hU : IsAffineOpen U) (hV : IsAffineOpen V) (hVU : V ≤ f ⁻¹ᵁ U) :
    (RingHom.ker (i.app U).hom).map (f.appLE U V hVU).hom =
      RingHom.ker (j.app V).hom := by
  have hpre : j ⁻¹ᵁ V ≤ g ⁻¹ᵁ (i ⁻¹ᵁ U) := by
    rw [← Scheme.Hom.comp_preimage, sq.w, Scheme.Hom.comp_preimage]
    exact Scheme.Hom.preimage_mono j hVU
  have h := (isIso_pushoutSection_iff sq hVU (UX := i ⁻¹ᵁ U) le_rfl
    (inf_eq_right.mpr hpre).symm).mp
    (isIso_pushoutSection_of_isAffineOpen sq hVU le_rfl
      (inf_eq_right.mpr hpre).symm hU hV (hU.preimage i))
  rw [Scheme.Hom.appLE_eq_app, Scheme.Hom.appLE_eq_app] at h
  exact pushout_kernel_eq _ _ _ _ h (i.app_surjective U hU)

private theorem idealPullbackMap_chart_surjective
    {Z Z' X Y : Scheme.{0}} {i : Z ⟶ X} {j : Z' ⟶ Y}
    [IsClosedImmersion i] {f : Y ⟶ X} {g : Z' ⟶ Z}
    (sq : IsPullback g j i f) {U : X.Opens} {V : Y.Opens}
    (hU : IsAffineOpen U) (hV : IsAffineOpen V) (hVU : V ≤ f ⁻¹ᵁ U) :
    Function.Surjective ((idealPullbackMap i j f g sq.w).app V) := by
  let F := Scheme.Modules.pullback f
  let m := idealPullbackMap i j f g sq.w
  let a := Scheme.Modules.pullbackPushforwardAdjunction f
  let K := idealModule i
  let e := s2e_idealModule_sections_equiv j V
  let L : Γ(F.obj K, V) →ₗ[Γ(Y, V)] RingHom.ker (j.app V).hom :=
    e.toLinearMap.comp (m.val.app (op V)).hom
  let L' : Γ(F.obj K, V) →ₗ[Γ(Y, V)] Γ(Y, V) :=
    (Submodule.subtype (RingHom.ker (j.app V).hom)).comp L
  let J : Ideal Γ(Y, V) := LinearMap.range L'
  have hgen : (RingHom.ker (i.app U).hom).map (f.appLE U V hVU).hom ≤ J := by
    apply Ideal.map_le_iff_le_comap.mpr
    intro r hr
    let s := (s2e_idealModule_sections_equiv i U).symm ⟨r, hr⟩
    let δ := homOfLE hVU
    let b := (F.obj K).presheaf.map δ.op ((a.unit.app K).app U s)
    change f.appLE U V hVU r ∈ LinearMap.range L'
    refine LinearMap.mem_range.mpr ⟨b, ?_⟩
    have hunit : a.unit.app K ≫ (Scheme.Modules.pushforward f).map m =
        idealPushforwardMap i j f g sq.w := by
      have h := (a.homEquiv K (idealModule j)).apply_symm_apply
        (idealPushforwardMap i j f g sq.w)
      exact h
    have hb : m.app V b =
        (idealModule j).presheaf.map δ.op ((idealPushforwardMap i j f g sq.w).app U s) := by
      have hU' := ConcreteCategory.congr_hom
        (congrArg (fun t => t.app U) hunit) s
      change m.app (f ⁻¹ᵁ U) ((a.unit.app K).app U s) =
        (idealPushforwardMap i j f g sq.w).app U s at hU'
      rw [← hU']
      exact (f5sheaf_hom_naturality_apply m δ _).symm
    let κ : idealModule j ⟶ f5sheaf_unit Y :=
      kernel.ι (SheafOfModules.unitToPushforwardObjUnit j.toRingCatSheafHom)
    let κ₀ : idealModule i ⟶ f5sheaf_unit X :=
      kernel.ι (SheafOfModules.unitToPushforwardObjUnit i.toRingCatSheafHom)
    let y := (idealPushforwardMap i j f g sq.w).app U s
    have he : (e ((idealModule j).presheaf.map δ.op y)).val =
        κ.app V ((idealModule j).presheaf.map δ.op y) :=
      s2e_idealModule_sections_equiv_coe j V _
    change (e (m.app V b)).val = f.appLE U V hVU r
    rw [hb]
    change (e ((idealModule j).presheaf.map δ.op y)).val = _
    rw [he, ← f5sheaf_hom_naturality_apply κ δ y]
    have hincl := ConcreteCategory.congr_hom
      (congrArg (fun t => t.app U) (idealPushforwardMap_inclusion i j f g sq.w)) s
    change κ.app (f ⁻¹ᵁ U) y = f.app U (κ₀.app U s) at hincl
    change Y.presheaf.map δ.op (κ.app (f ⁻¹ᵁ U) y) = _
    rw [hincl]
    have hs := s2e_idealModule_sections_equiv_coe i U s
    change ((s2e_idealModule_sections_equiv i U) s).val =
      κ₀.app U s at hs
    rw [← hs]
    change Y.presheaf.map δ.op
      (f.app U (((s2e_idealModule_sections_equiv i U)
        ((s2e_idealModule_sections_equiv i U).symm ⟨r, hr⟩)).val)) = _
    rw [LinearEquiv.apply_symm_apply]
    rfl
  rw [chartKernelExtension sq hU hV hVU] at hgen
  intro y
  have hy : (e y).val ∈ LinearMap.range L' := hgen (e y).property
  obtain ⟨x, hx⟩ := LinearMap.mem_range.mp hy
  exact ⟨x, e.injective (Subtype.ext hx)⟩

private theorem idealPullbackMap_epi
    {Z Z' X Y : Scheme.{0}} {i : Z ⟶ X} {j : Z' ⟶ Y}
    [IsClosedImmersion i] {f : Y ⟶ X} {g : Z' ⟶ Z}
    (sq : IsPullback g j i f) : Epi (idealPullbackMap i j f g sq.w) := by
  let F := SheafOfModules.toSheaf Y.ringCatSheaf
  let q := F.map (idealPullbackMap i j f g sq.w)
  have hq : Epi q := by
    apply (TopCat.Sheaf.isLocallySurjective_iff_epi q).mp
    apply (TopCat.Presheaf.isLocallySurjective_iff q.hom).mpr
    intro W t y hy
    obtain ⟨U, hU, hyU, _⟩ := exists_isAffineOpen_mem_and_subset (X := X)
      (U := ⊤) (x := f y) (show f y ∈ (⊤ : X.Opens) from trivial)
    have hy' : y ∈ W ⊓ f ⁻¹ᵁ U := ⟨hy, hyU⟩
    obtain ⟨V, hV, hyV, hVW⟩ := exists_isAffineOpen_mem_and_subset hy'
    refine ⟨V, hVW.trans inf_le_left, ?_, hyV⟩
    exact idealPullbackMap_chart_surjective sq hU hV (hVW.trans inf_le_right) _
  exact F.epi_of_epi_map hq

private theorem quotientComparisonOfEpiKernelMap
    {C D : Type*} [Category C] [Category D] [Abelian C] [Abelian D]
    (F : C ⥤ D) [F.IsLeftAdjoint] [F.PreservesZeroMorphisms]
    {A B : C} (p : A ⟶ B) [Epi p] {A' B' : D} (q : A' ⟶ B') [Epi q]
    (u : F.obj A ⟶ A') [IsIso u] (m : F.obj (kernel p) ⟶ kernel q) [Epi m]
    (hm : m ≫ kernel.ι q = F.map (kernel.ι p) ≫ u) :
    ∃ e : F.obj B ≅ B', F.map p ≫ e.hom = u ≫ q := by
  have hp : IsColimit (CokernelCofork.ofπ p (kernel.condition p)) :=
    CokernelCofork.IsColimit.ofπ' p (kernel.condition p) fun t ht =>
      ⟨Abelian.epiDesc p t ht, Abelian.comp_epiDesc p t ht⟩
  let c := isColimitCoforkMapOfIsColimit' F (kernel.condition p) hp
  have hd : F.map (kernel.ι p) ≫ u ≫ q = 0 := by
    rw [← Category.assoc, ← hm, Category.assoc, kernel.condition, comp_zero]
  have hc : kernel.ι q ≫ inv u ≫ F.map p = 0 := by
    apply (cancel_epi m).mp
    rw [comp_zero, ← Category.assoc, hm, Category.assoc, IsIso.hom_inv_id_assoc,
      ← F.map_comp, kernel.condition, Functor.map_zero]
  let α := c.desc (CokernelCofork.ofπ (u ≫ q) hd)
  let β := Abelian.epiDesc q (inv u ≫ F.map p) hc
  have hα : F.map p ≫ α = u ≫ q :=
    c.fac (CokernelCofork.ofπ (u ≫ q) hd) WalkingParallelPair.one
  have hβ : q ≫ β = inv u ≫ F.map p :=
    Abelian.comp_epiDesc q _ hc
  refine ⟨⟨α, β, ?_, ?_⟩, hα⟩
  · rw [← cancel_epi (F.map p), ← Category.assoc, hα, Category.assoc, hβ,
      IsIso.hom_inv_id_assoc, Category.comp_id]
  · rw [← cancel_epi q, ← Category.assoc, hβ, Category.assoc, hα,
      IsIso.inv_hom_id_assoc, Category.comp_id]

theorem closedSubschemeStructureMap_comap_aux {X Y : Scheme.{0}} (I : X.IdealSheafData) (f : Y ⟶ X) :
    f5sheaf_QuotIso
      ((Scheme.Modules.pullback f).map (closedSubschemeStructureMap I))
      (f5sheaf_pullbackUnit f ≫ closedSubschemeStructureMap (I.comap f)) := by
  let J := I.comap f
  let i := I.subschemeι
  let j := J.subschemeι
  let g := (I.comapIso f).hom ≫ pullback.snd f i
  have sq : IsPullback g j i f := by
    have h : IsPullback (I.comapIso f).hom j (pullback.fst f i) (𝟙 Y) :=
      IsPullback.of_horiz_isIso ⟨by
        rw [Category.comp_id]
        exact I.comapIso_hom_fst f⟩
    simpa only [g, Category.id_comp] using h.paste_horiz (IsPullback.of_hasPullback f i).flip
  let F := Scheme.Modules.pullback f
  let p := closedSubschemeStructureMap I
  let q := closedSubschemeStructureMap J
  let u := f5sheaf_pullbackUnit f
  let m : F.obj (kernel p) ⟶ kernel q := idealPullbackMap i j f g sq.w
  have hm : m ≫ kernel.ι q = F.map (kernel.ι p) ≫ u :=
    idealPullbackMap_inclusion i j f g sq.w
  letI : Epi m := idealPullbackMap_epi sq
  letI : Epi p := closedSubschemeStructureMap_epi_aux I
  letI : Epi q := closedSubschemeStructureMap_epi_aux J
  letI : IsIso u := inferInstanceAs
    (IsIso (SheafOfModules.pullbackObjUnitToUnit f.toRingCatSheafHom))
  exact quotientComparisonOfEpiKernelMap F p q u m hm

#print axioms fixedHilbertFamily_comap_aux
#print axioms closedSubschemeStructureMap_epi_aux
#print axioms closedSubschemeStructureMap_comap_aux

end HodgeLean.Foundations.Library.Hilbert
