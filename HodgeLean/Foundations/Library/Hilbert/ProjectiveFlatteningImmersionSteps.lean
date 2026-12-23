module

public import HodgeLean.Foundations.Library.Hilbert.RelativeHilbertSectionQuotientDefs
public import HodgeLean.Foundations.Library.Hilbert.ProjectiveFlatteningRanksDefs
import HodgeLean.Foundations.BundleResolution.ModulePullbackTransportHelpers
import HodgeLean.Foundations.Library.Hilbert.HilbertFibreIdentificationProofs
import HodgeLean.Foundations.Library.BaseChange.AffinePushforwardLocalization
import HodgeLean.Foundations.Library.BaseChange.LineCoherence
import HodgeLean.Ported.NYLL.SchemeTheory.ProjectiveSpace.TwistingSheafFiniteType
import HodgeLean.Ported.NYLL.SchemeTheory.Modules.Quasicoherent.QuasicoherentLocal
import Mathlib.CategoryTheory.Adjunction.Mates

/-! # Generic steps for base change along an immersion of bases (chain B, B6)

Implication from two pasted commuting squares, `X'' → X' → X` over `Y'' → Y' → Y`, to the
factorization of the degree-zero base change map along the composite `Y'' → Y` as the pullback
of the first comparison followed by the second comparison
(`pushforwardBaseChangeMap_comp_base`), and transport of invertibility along equalities of the
horizontal maps (`pushforwardBaseChangeMap_isIso_of_eq`). The proof of the first is the one of
`ProjectiveFlatteningRanksProofs.pushforwardBaseChangeMap_pasteBase_aux` (mates of pasted
squares, Mathlib `mateEquiv_vcomp`), with its private helpers copied here, so that modules below
`ProjectiveFlatteningRanksProofs` can use it. Also: the module `F = i_* (pr₁ ∘ i)^* 𝒪(d)` of
`projectiveFlattening_ambientBaseChangeEventually_of_stratum` and its pullbacks are
quasi-coherent (`ambientTwist_pullback_isQuasicoherent`).

Not claimed: anything in positive cohomological degree.
-/

@[expose] public section

noncomputable section

open AlgebraicGeometry CategoryTheory
open HodgeLean.Foundations.Curves.Picard.Families (Product)

namespace HodgeLean.Foundations.Library.Hilbert.ProjectiveFlatteningImmersionSteps

open Scheme.Modules
open HodgeLean.Foundations.BundleResolution (i1_module_pullback_factorization_coherence
  i1_module_pullbackComp_assoc)

private abbrev comparisonSquare {X Y X' Y' : Scheme.{0}}
    (p : X ⟶ Y) (p' : X' ⟶ Y') (a : X' ⟶ X) (b : Y' ⟶ Y)
    (w : p' ≫ b = a ≫ p) :
    TwoSquare (pullback b) (pullback p) (pullback p') (pullback a) :=
  (pullbackComp p' b ≪≫ pullbackCongr w ≪≫ (pullbackComp a p).symm).hom

private theorem comparisonSquare_mate {X Y X' Y' : Scheme.{0}}
    (p : X ⟶ Y) (p' : X' ⟶ Y') (a : X' ⟶ X) (b : Y' ⟶ Y)
    (w : p' ≫ b = a ≫ p) (M : X.Modules) :
    (mateEquiv (pullbackPushforwardAdjunction p) (pullbackPushforwardAdjunction p')
      (comparisonSquare p p' a b w)).app M = pushforwardBaseChangeMap p p' a b w M := by
  let E := (pullbackPushforwardAdjunction p').homEquiv
    ((pullback b).obj ((pushforward p).obj M)) ((pullback a).obj M)
  apply E.symm.injective
  exact (mateEquiv_counit (pullbackPushforwardAdjunction p)
    (pullbackPushforwardAdjunction p') (comparisonSquare p p' a b w) M).trans
      (E.symm_apply_apply _).symm

private theorem comparisonCongr_comp {X Y : Scheme.{0}} {f g h : X ⟶ Y}
    (e : f = g) (e' : g = h) (N : Y.Modules) :
    (pullbackCongr e).hom.app N ≫ (pullbackCongr e').hom.app N =
      (pullbackCongr (e.trans e')).hom.app N := by
  subst g
  subst h
  simp only [pullbackCongr, eqToIso_refl, Iso.refl_hom, NatTrans.id_app, Category.id_comp]

private theorem comparisonCongr_refl {X Y : Scheme.{0}} (f : X ⟶ Y) (N : Y.Modules) :
    (pullbackCongr (rfl : f = f)).hom.app N = 𝟙 _ := rfl

set_option maxHeartbeats 400000 in
private theorem comparisonSquare_paste {X Y X' Y' X'' Y'' : Scheme.{0}}
    (p : X ⟶ Y) (p' : X' ⟶ Y') (p'' : X'' ⟶ Y'')
    (a : X' ⟶ X) (b : Y' ⟶ Y) (a' : X'' ⟶ X') (b' : Y'' ⟶ Y')
    (w : p' ≫ b = a ≫ p) (w' : p'' ≫ b' = a' ≫ p')
    (w'' : p'' ≫ (b' ≫ b) = (a' ≫ a) ≫ p) :
    (comparisonSquare p p'' (a' ≫ a) (b' ≫ b) w'').whiskerTop (pullbackComp b' b).hom =
      (TwoSquare.hComp (comparisonSquare p p' a b w)
        (comparisonSquare p' p'' a' b' w')).whiskerBottom (pullbackComp a' a).hom := by
  apply NatTrans.ext
  funext N
  simp only [TwoSquare.whiskerTop_app, TwoSquare.whiskerBottom_app, TwoSquare.hComp_app,
    comparisonSquare, Iso.trans_hom, Iso.symm_hom, NatTrans.comp_app, Functor.comp_obj,
    Functor.map_comp, Category.assoc]
  apply (cancel_mono ((pullbackComp (a' ≫ a) p).hom.app N)).mp
  simp only [Category.assoc, Iso.inv_hom_id_app, Category.comp_id]
  let e : p'' ≫ (b' ≫ b) = (a' ≫ p') ≫ b :=
    (Category.assoc _ _ _).symm.trans (congrArg (· ≫ b) w')
  let f : (a' ≫ p') ≫ b = (a' ≫ a) ≫ p :=
    (Category.assoc _ _ _).trans
      ((congrArg (a' ≫ ·) w).trans (Category.assoc _ _ _).symm)
  have hb := i1_module_pullback_factorization_coherence p'' b' b
    (b' ≫ b) (a' ≫ p') ((a' ≫ p') ≫ b) rfl w' e rfl N
  have ha := i1_module_pullback_factorization_coherence a' p' b
    (a ≫ p) (a' ≫ p') ((a' ≫ a) ≫ p) w rfl rfl f N
  have hc := i1_module_pullbackComp_assoc a' a p N
  have hAssocCongr :
      (pullbackCongr (Category.assoc a' a p).symm).hom.app N = 𝟙 _ := rfl
  simp only [comparisonCongr_refl, hAssocCongr, Functor.map_comp, Functor.map_id,
    Category.comp_id, Category.id_comp, Category.assoc] at hb ha
  have hc' : (pullback a').map ((pullbackComp a p).inv.app N) ≫
      (pullbackComp a' a).hom.app ((pullback p).obj N) ≫
      (pullbackComp (a' ≫ a) p).hom.app N =
      (pullbackComp a' (a ≫ p)).hom.app N :=
    ((pullback a').mapIso ((pullbackComp a p).app N)).inv_comp_eq.mpr hc.symm
  have ha' :
      (pullback a').map ((pullbackComp p' b).hom.app N) ≫
        (pullback a').map ((pullbackCongr w).hom.app N) ≫
        (pullbackComp a' (a ≫ p)).hom.app N =
      (pullbackComp a' p').hom.app ((pullback b).obj N) ≫
        (pullbackComp (a' ≫ p') b).hom.app N ≫ (pullbackCongr f).hom.app N := by
    refine (congrArg (fun m => (pullback a').map ((pullbackComp p' b).hom.app N) ≫
      (pullback a').map ((pullbackCongr w).hom.app N) ≫ m)
      (Category.comp_id ((pullbackComp a' (a ≫ p)).hom.app N)).symm).trans ha
  rw [hc', ← comparisonCongr_comp e f N, reassoc_of% hb]
  let i := (pullbackComp a' p').app ((pullback b).obj N)
  have hTail := i.inv_comp_eq.mpr ha'
  exact congrArg (fun m => (pullbackComp p'' b').hom.app ((pullback b).obj N) ≫
    (pullbackCongr w').hom.app ((pullback b).obj N) ≫ m) hTail.symm

private theorem comparisonMate_whiskerTop
    {A B C D : Type*} [Category* A] [Category* B] [Category* C] [Category* D]
    {L : A ⥤ B} {R : B ⥤ A} {L' : C ⥤ D} {R' : D ⥤ C}
    {G G' : A ⥤ C} {H : B ⥤ D}
    (adj : L ⊣ R) (adj' : L' ⊣ R') (square : TwoSquare G' L L' H) (α : G ⟶ G') :
    mateEquiv adj adj' (square.whiskerTop α) =
      (mateEquiv adj adj' square).whiskerRight α := by
  apply NatTrans.ext
  funext N
  apply (adj'.homEquiv _ _).symm.injective
  simp only [Adjunction.homEquiv_counit, TwoSquare.whiskerRight_app, Functor.comp_obj,
    Functor.map_comp, Category.assoc, mateEquiv_counit, TwoSquare.whiskerTop_app]

private theorem comparisonMate_whiskerBottom
    {A B C D : Type*} [Category* A] [Category* B] [Category* C] [Category* D]
    {L : A ⥤ B} {R : B ⥤ A} {L' : C ⥤ D} {R' : D ⥤ C}
    {G : A ⥤ C} {H H' : B ⥤ D}
    (adj : L ⊣ R) (adj' : L' ⊣ R') (square : TwoSquare G L L' H) (α : H ⟶ H') :
    mateEquiv adj adj' (square.whiskerBottom α) =
      (mateEquiv adj adj' square).whiskerLeft α := by
  apply NatTrans.ext
  funext N
  apply (adj'.homEquiv _ _).symm.injective
  simp only [Adjunction.homEquiv_counit, TwoSquare.whiskerLeft_app, Functor.comp_obj,
    Functor.map_comp, Category.assoc, mateEquiv_counit, TwoSquare.whiskerBottom_app,
    Adjunction.counit_naturality, reassoc_of% (mateEquiv_counit adj adj' square N),
    α.naturality]

/-- Degree-zero base change along a composite of bases: for pasted commuting squares, the
comparison along `b' ≫ b` is the pullback along `b'` of the comparison along `b`, followed by the
comparison along `b'` for the pulled-back module.
Source: Mathlib, `CategoryTheory.mateEquiv_vcomp` (mates of vertically pasted squares),
checked against source. -/
theorem pushforwardBaseChangeMap_comp_base {X Y X' Y' X'' Y'' : Scheme.{0}}
    (p : X ⟶ Y) (p' : X' ⟶ Y') (p'' : X'' ⟶ Y'')
    (a : X' ⟶ X) (b : Y' ⟶ Y) (a' : X'' ⟶ X') (b' : Y'' ⟶ Y')
    (w : p' ≫ b = a ≫ p) (w' : p'' ≫ b' = a' ≫ p') (M : X.Modules) :
    let w'' : p'' ≫ (b' ≫ b) = (a' ≫ a) ≫ p := by
      rw [← Category.assoc, w', Category.assoc, w, Category.assoc]
    (Scheme.Modules.pullbackComp b' b).hom.app ((Scheme.Modules.pushforward p).obj M) ≫
        Scheme.Modules.pushforwardBaseChangeMap p p'' (a' ≫ a) (b' ≫ b) w'' M =
      (Scheme.Modules.pullback b').map (Scheme.Modules.pushforwardBaseChangeMap p p' a b w M) ≫
        Scheme.Modules.pushforwardBaseChangeMap p' p'' a' b' w'
          ((Scheme.Modules.pullback a).obj M) ≫
        (Scheme.Modules.pushforward p'').map ((Scheme.Modules.pullbackComp a' a).hom.app M) := by
  dsimp only
  let outer : p'' ≫ (b' ≫ b) = (a' ≫ a) ≫ p := by
    rw [← Category.assoc, w', Category.assoc, w, Category.assoc]
  let A := pullbackPushforwardAdjunction p
  let B := pullbackPushforwardAdjunction p'
  let C := pullbackPushforwardAdjunction p''
  let U := comparisonSquare p p' a b w
  let V := comparisonSquare p' p'' a' b' w'
  have h := congrArg (mateEquiv A C)
    (comparisonSquare_paste p p' p'' a b a' b' w w' outer)
  change mateEquiv A C _ = mateEquiv A C ((U.hComp V).whiskerBottom _) at h
  rw [comparisonMate_whiskerTop, comparisonMate_whiskerBottom, mateEquiv_vcomp A B C U V] at h
  have hM := NatTrans.congr_app h M
  dsimp only [A, B, C, U, V] at hM
  simpa only [TwoSquare.whiskerLeft_app, TwoSquare.whiskerRight_app, TwoSquare.vComp_app,
    Functor.comp_obj, Category.assoc, comparisonSquare_mate] using hM

#print axioms pushforwardBaseChangeMap_comp_base

/-- An invertible degree-zero base change map stays invertible along equalities of the two
horizontal maps of the square. -/
theorem pushforwardBaseChangeMap_isIso_of_eq {X Y X' Y' : Scheme.{0}}
    (p : X ⟶ Y) (p' : X' ⟶ Y') {a a' : X' ⟶ X} {b b' : Y' ⟶ Y} (ha : a = a') (hb : b = b')
    (w : p' ≫ b = a ≫ p) (w' : p' ≫ b' = a' ≫ p) (M : X.Modules)
    (h : IsIso (pushforwardBaseChangeMap p p' a b w M)) :
    IsIso (pushforwardBaseChangeMap p p' a' b' w' M) := by
  subst ha hb
  exact h

#print axioms pushforwardBaseChangeMap_isIso_of_eq

/-- The degree twist on `ℙⁿ_ℂ` is quasi-coherent. -/
private theorem degreeTwist_isQuasicoherent (n d : ℕ) :
    (projectiveDegreeTwist n d).IsQuasicoherent := by
  let X := (degreeProjectiveSpace n).left
  let L := projectiveDegreeTwist n d
  letI : (HodgeLean.Foundations.Curves.Picard.LineBundles.unit X).IsQuasicoherent :=
    HodgeLean.Foundations.Curves.Picard.LineBundles.unit_isQuasicoherent X
  exact (SheafOfModules.isQuasicoherent X.ringCatSheaf).prop_of_iso
    ((Scheme.Modules.sheafOfModulesEquivalence X).functor.mapIso
      (MonoidalCategory.leftUnitor L))
    (ProjSpace.isQuasicoherent_tensor_twistingSheaf ℂ n
      (HodgeLean.Foundations.Curves.Picard.LineBundles.unit X) d)

/-- The module `F = i_* (pr₁ ∘ i)^* 𝒪(d)` on `ℙⁿ_S` is quasi-coherent, and so is its pullback
along any morphism.
Source: Hartshorne, Algebraic Geometry, GTM 52 (1977), Ch. II, Prop. 5.8 (pullback and affine
pushforward preserve quasi-coherence), citation not checked against the text. -/
theorem ambientTwist_pullback_isQuasicoherent (n d : ℕ) {S : Over (Spec ↧ℂ)}
    (J : (Product (degreeProjectiveSpace n) S).IdealSheafData) {W : Scheme.{0}}
    (a : W ⟶ Product (degreeProjectiveSpace n) S) :
    ((Scheme.Modules.pushforward J.subschemeι).obj
        ((Scheme.Modules.pullback (J.subschemeι ≫
          Limits.pullback.fst (degreeProjectiveSpace n).hom S.hom)).obj
            (projectiveDegreeTwist n d))).IsQuasicoherent ∧
      ((Scheme.Modules.pullback a).obj ((Scheme.Modules.pushforward J.subschemeι).obj
        ((Scheme.Modules.pullback (J.subschemeι ≫
          Limits.pullback.fst (degreeProjectiveSpace n).hom S.hom)).obj
            (projectiveDegreeTwist n d)))).IsQuasicoherent := by
  letI : (projectiveDegreeTwist n d).IsQuasicoherent := degreeTwist_isQuasicoherent n d
  letI : ((Scheme.Modules.pullback (J.subschemeι ≫
      Limits.pullback.fst (degreeProjectiveSpace n).hom S.hom)).obj
        (projectiveDegreeTwist n d)).IsQuasicoherent :=
    HilbertFibreIdentificationProofs.pullback_isQuasicoherent _ _
  letI : ((Scheme.Modules.pushforward J.subschemeι).obj
      ((Scheme.Modules.pullback (J.subschemeι ≫
        Limits.pullback.fst (degreeProjectiveSpace n).hom S.hom)).obj
          (projectiveDegreeTwist n d))).IsQuasicoherent :=
    Scheme.Modules.isQuasicoherent_affinePushforward J.subschemeι _
  exact ⟨inferInstance, HilbertFibreIdentificationProofs.pullback_isQuasicoherent _ _⟩

#print axioms ambientTwist_pullback_isQuasicoherent

end HodgeLean.Foundations.Library.Hilbert.ProjectiveFlatteningImmersionSteps
