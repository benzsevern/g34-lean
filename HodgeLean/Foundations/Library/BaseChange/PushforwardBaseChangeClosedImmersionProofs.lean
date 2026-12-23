module

public import HodgeLean.Foundations.Library.Hilbert.RelativeHilbertSectionQuotientDefs
import HodgeLean.Foundations.Library.BundleResolution.ModulePullbackTransportHelpers
import HodgeLean.Foundations.Library.BaseChange.AffineOpenTensorEquiv
import HodgeLean.Foundations.Library.BaseChange.AffinePushforwardLocalization
import Mathlib.AlgebraicGeometry.Morphisms.Flat
import Mathlib.RingTheory.IsTensorProduct
import Mathlib.Topology.Sheaves.SheafCondition.Sites

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace TensorProduct
open HodgeLean.Foundations.Library.BaseChange
open scoped TensorProduct
open AlgebraicGeometry.Scheme.Modules (pushforwardBaseChangeMap)

namespace AlgebraicGeometry.Scheme.Modules

private abbrev pullbackSquare {X Y X' Y' : Scheme.{0}}
    (p : X ⟶ Y) (p' : X' ⟶ Y') (a : X' ⟶ X) (b : Y' ⟶ Y)
    (w : p' ≫ b = a ≫ p) :
    TwoSquare (pullback b) (pullback p) (pullback p') (pullback a) :=
  (pullbackComp p' b ≪≫ pullbackCongr w ≪≫ (pullbackComp a p).symm).hom

private theorem mate_pullbackSquare {X Y X' Y' : Scheme.{0}}
    (p : X ⟶ Y) (p' : X' ⟶ Y') (a : X' ⟶ X) (b : Y' ⟶ Y)
    (w : p' ≫ b = a ≫ p) (M : X.Modules) :
    (mateEquiv (pullbackPushforwardAdjunction p) (pullbackPushforwardAdjunction p')
      (pullbackSquare p p' a b w)).app M = pushforwardBaseChangeMap p p' a b w M := by
  let A := pullbackPushforwardAdjunction p
  let B := pullbackPushforwardAdjunction p'
  let S := pullbackSquare p p' a b w
  let E := B.homEquiv ((pullback b).obj ((pushforward p).obj M)) ((pullback a).obj M)
  apply E.symm.injective
  have h := mateEquiv_counit A B S M
  change E.symm ((mateEquiv A B S).app M) =
    S.app ((pushforward p).obj M) ≫ (pullback a).map (A.counit.app M) at h
  exact h.trans (E.symm_apply_apply _).symm

private theorem pullbackCongr_post {W X Y : Scheme.{0}} {f g : X ⟶ Y}
    (h : f = g) (k : W ⟶ X) (T : Y.Modules) :
    (pullback k).map ((pullbackCongr h).hom.app T) ≫ (pullbackComp k g).hom.app T =
      (pullbackComp k f).hom.app T ≫
        (pullbackCongr (congrArg (k ≫ ·) h)).hom.app T := by
  cases h
  change (pullback k).map (𝟙 ((pullback f).obj T)) ≫ (pullbackComp k f).hom.app T =
    (pullbackComp k f).hom.app T ≫ 𝟙 _
  let j := (pullbackComp k f).hom.app T
  have hmap := (pullback k).map_id ((pullback f).obj T)
  exact (congrArg (fun m => m ≫ j) hmap).trans
    ((Category.id_comp j).trans (Category.comp_id j).symm)

private theorem pullbackCongr_pre {W X Y : Scheme.{0}} {f g : W ⟶ X}
    (h : f = g) (k : X ⟶ Y) (T : Y.Modules) :
    (pullbackCongr h).hom.app ((pullback k).obj T) ≫ (pullbackComp g k).hom.app T =
      (pullbackComp f k).hom.app T ≫
        (pullbackCongr (congrArg (· ≫ k) h)).hom.app T := by
  subst g
  simp only [pullbackCongr, eqToIso_refl, Iso.refl_hom, NatTrans.id_app,
    Category.id_comp, Category.comp_id]

private theorem pullbackCongr_trans {X Y : Scheme.{0}} {f g k : X ⟶ Y}
    (h : f = g) (h' : g = k) (T : Y.Modules) :
    (pullbackCongr h).hom.app T ≫ (pullbackCongr h').hom.app T =
      (pullbackCongr (h.trans h')).hom.app T := by
  subst g
  subst k
  simp only [pullbackCongr, eqToIso_refl, Iso.refl_hom, NatTrans.id_app, Category.id_comp]

set_option maxHeartbeats 400000 in
private theorem pullback_pasting_path {X Y X' Y' Z Z' : Scheme.{0}}
    (p : X ⟶ Y) (p' : X' ⟶ Y') (a : X' ⟶ X) (b : Y' ⟶ Y)
    (i : Z ⟶ X) (i' : Z' ⟶ X') (c : Z' ⟶ Z)
    (w : p' ≫ b = a ≫ p) (v : i' ≫ a = c ≫ i)
    (u : (i' ≫ p') ≫ b = c ≫ (i ≫ p)) (T : Y.Modules) :
      (pullbackComp i' p').inv.app ((pullback b).obj T) ≫
        (pullback i').map ((pullbackComp p' b).hom.app T) ≫
        (pullback i').map ((pullbackCongr w).hom.app T) ≫
        (pullback i').map ((pullbackComp a p).inv.app T) ≫
        (pullbackComp i' a).hom.app ((pullback p).obj T) ≫
        (pullbackCongr v).hom.app ((pullback p).obj T) ≫
        (pullbackComp (c ≫ i) p).hom.app T =
      (pullbackComp (i' ≫ p') b).hom.app T ≫ (pullbackCongr u).hom.app T := by
  have h₁ := HodgeLean.Foundations.BundleResolution.i1_module_pullbackComp_assoc i' p' b T
  have h₂ := HodgeLean.Foundations.BundleResolution.i1_module_pullbackComp_assoc i' a p T
  have h₁' :
      (pullbackComp i' p').inv.app ((pullback b).obj T) ≫
        (pullback i').map ((pullbackComp p' b).hom.app T) =
      (pullbackComp (i' ≫ p') b).hom.app T ≫ (pullbackComp i' (p' ≫ b)).inv.app T := by
    apply ((pullbackComp i' p').app ((pullback b).obj T)).inv_comp_eq.mpr
    exact (((pullbackComp i' (p' ≫ b)).app T).eq_comp_inv.mpr h₁).trans
      (Category.assoc _ _ _)
  have h₂' : (pullbackComp i' (a ≫ p)).hom.app T =
      (pullback i').map ((pullbackComp a p).inv.app T) ≫
        (pullbackComp i' a).hom.app ((pullback p).obj T) ≫
        (pullbackComp (i' ≫ a) p).hom.app T := by
    exact ((pullback i').mapIso ((pullbackComp a p).app T)).eq_inv_comp.mpr h₂
  have h₂q :
      (pullback i').map ((pullbackComp a p).inv.app T) ≫
        (pullbackComp i' a).hom.app ((pullback p).obj T) ≫
        (pullbackComp (i' ≫ a) p).hom.app T ≫ (pullbackCongr (congrArg (· ≫ p) v)).hom.app T =
      (pullbackComp i' (a ≫ p)).hom.app T ≫ (pullbackCongr (congrArg (· ≫ p) v)).hom.app T := by
    let x := (pullback i').map ((pullbackComp a p).inv.app T)
    let y := (pullbackComp i' a).hom.app ((pullback p).obj T)
    let z := (pullbackComp (i' ≫ a) p).hom.app T
    let q := (pullbackCongr (congrArg (· ≫ p) v)).hom.app T
    have ha := (Category.assoc x (y ≫ z) q).trans
      (congrArg (fun t => x ≫ t) (Category.assoc y z q))
    exact ha.symm.trans (congrArg (fun k => k ≫ q) h₂'.symm)
  let q := (pullbackCongr (congrArg (· ≫ p) v)).hom.app T
  let r := (pullbackCongr (congrArg (i' ≫ ·) w)).hom.app T
  let l := (pullbackComp i' (p' ≫ b)).hom.app T
  let m := (pullback i').map ((pullbackCongr w).hom.app T)
  let n := (pullbackComp i' (a ≫ p)).hom.app T
  have hpost : m ≫ n ≫ q = l ≫ r ≫ q :=
    (Category.assoc m n q).symm.trans
      ((congrArg (fun k => k ≫ q) (pullbackCongr_post w i' T)).trans (Category.assoc l r q))
  let x := (pullbackComp i' p').inv.app ((pullback b).obj T)
  let y := (pullback i').map ((pullbackComp p' b).hom.app T)
  let z := (pullbackComp (i' ≫ p') b).hom.app T
  let l' := (pullbackComp i' (p' ≫ b)).inv.app T
  have hprefix : x ≫ y ≫ l ≫ r ≫ q = z ≫ l' ≫ l ≫ r ≫ q :=
    (Category.assoc x y (l ≫ r ≫ q)).symm.trans
      ((congrArg (fun k => k ≫ l ≫ r ≫ q) h₁').trans (Category.assoc z l' (l ≫ r ≫ q)))
  rw [pullbackCongr_pre v p T, h₂q, hpost, hprefix]
  have hc := ((pullbackComp i' (p' ≫ b)).app T).inv_hom_id_assoc (r ≫ q)
  have ht := pullbackCongr_trans (congrArg (i' ≫ ·) w) (congrArg (· ≫ p) v) T
  exact congrArg (fun k => z ≫ k) (hc.trans ht)

set_option maxHeartbeats 400000 in
private theorem pullbackSquare_paste {X Y X' Y' Z Z' : Scheme.{0}}
    (p : X ⟶ Y) (p' : X' ⟶ Y') (a : X' ⟶ X) (b : Y' ⟶ Y)
    (i : Z ⟶ X) (i' : Z' ⟶ X') (c : Z' ⟶ Z)
    (w : p' ≫ b = a ≫ p) (v : i' ≫ a = c ≫ i)
    (u : (i' ≫ p') ≫ b = c ≫ (i ≫ p)) :
    (pullbackSquare (i ≫ p) (i' ≫ p') c b u).whiskerLeft (pullbackComp i p).inv =
      (TwoSquare.vComp (pullbackSquare p p' a b w)
        (pullbackSquare i i' c a v)).whiskerRight (pullbackComp i' p').inv := by
  apply NatTrans.ext
  funext T
  simp only [TwoSquare.whiskerLeft_app, TwoSquare.whiskerRight_app, TwoSquare.vComp_app,
    pullbackSquare, Iso.trans_hom, Iso.symm_hom, NatTrans.comp_app, Functor.comp_obj,
    Functor.map_comp, Category.assoc]
  apply (cancel_mono ((pullback c).map ((pullbackComp i p).hom.app T))).mp
  simp only [Category.assoc, ← Functor.map_comp, Iso.inv_hom_id_app, Functor.map_id,
    Category.comp_id]
  have h₃ := HodgeLean.Foundations.BundleResolution.i1_module_pullbackComp_assoc c i p T
  have h₃' :
      (pullbackComp c i).inv.app ((pullback p).obj T) ≫
        (pullback c).map ((pullbackComp i p).hom.app T) ≫
        (pullbackComp c (i ≫ p)).hom.app T = (pullbackComp (c ≫ i) p).hom.app T := by
    exact ((pullbackComp c i).app ((pullback p).obj T)).inv_comp_eq.mpr h₃
  apply (cancel_mono ((pullbackComp c (i ≫ p)).hom.app T)).mp
  simp only [Functor.map_comp, Category.assoc, Iso.inv_hom_id_app_assoc,
    Iso.inv_hom_id_app, Category.comp_id]
  rw [h₃']
  have hmap := (pullback c).map_id ((pullback (i ≫ p)).obj T)
  rw [hmap, Category.id_comp, Iso.inv_hom_id_app, Category.comp_id]
  exact (pullback_pasting_path p p' a b i i' c w v u T).symm

private theorem sectionUnitOn_full {X Y : Scheme.{0}} (f : X ⟶ Y)
    (N : Y.Modules) (U : Y.Opens) (z : Γ(N, U)) :
    sectionUnitOn f N U (f ⁻¹ᵁ U) le_rfl z =
      ((pullbackPushforwardAdjunction f).unit.app N).app U z := by
  let P := (pullback f).obj N
  let t := ((pullbackPushforwardAdjunction f).unit.app N).app U z
  let V := f ⁻¹ᵁ U
  change P.presheaf.map (homOfLE (show V ≤ V from le_rfl)).op t = t
  have hi : (homOfLE (show V ≤ V from le_rfl)).op = 𝟙 (op V) := rfl
  rw [hi, P.presheaf.map_id]
  rfl

private theorem sectionUnitOn_naturality {X Y : Scheme.{0}} (f : X ⟶ Y)
    {M N : Y.Modules} (k : M ⟶ N) (U : Y.Opens) (V : X.Opens)
    (h : V ≤ f ⁻¹ᵁ U) (s : Γ(M, U)) :
    ((pullback f).map k).app V (sectionUnitOn f M U V h s) =
      sectionUnitOn f N U V h (k.app U s) := by
  let η := (pullbackPushforwardAdjunction f).unit
  let t := (η.app M).app U s
  have hn := congrArg (fun φ => φ t)
    (((pullback f).map k).mapPresheaf.naturality (homOfLE h).op)
  have hu := congrArg (fun φ => φ.app U s) (η.naturality k)
  change (η.app N).app U (k.app U s) =
    ((pullback f).map k).app (f ⁻¹ᵁ U) t at hu
  change _ = ((pullback f).obj N).presheaf.map (homOfLE h).op
    ((η.app N).app U (k.app U s))
  rw [hu]
  exact hn

set_option maxHeartbeats 400000 in
private theorem comparison_on_units {X Y X' Y' : Scheme.{0}}
    (p : X ⟶ Y) (p' : X' ⟶ Y') (a : X' ⟶ X) (b : Y' ⟶ Y)
    (w : p' ≫ b = a ≫ p) (M : X.Modules)
    (U : Y.Opens) (V : Y'.Opens) (hv : V ≤ b ⁻¹ᵁ U)
    (hw : p' ⁻¹ᵁ V ≤ a ⁻¹ᵁ (p ⁻¹ᵁ U)) (s : Γ(M, p ⁻¹ᵁ U)) :
    (pushforwardBaseChangeMap p p' a b w M).app V
      (sectionUnitOn b ((pushforward p).obj M) U V hv s) =
    sectionUnitOn a M (p ⁻¹ᵁ U) (p' ⁻¹ᵁ V) hw s := by
  let N := (pushforward p).obj M
  let A := pullbackPushforwardAdjunction p
  let B := pullbackPushforwardAdjunction p'
  let k := pushforwardBaseChangeMap p p' a b w M
  let t := sectionUnitOn b N U V hv s
  have hκ := mateEquiv_counit A B (pullbackSquare p p' a b w) M
  rw [mate_pullbackSquare] at hκ
  have hk := congrArg (fun φ => φ.app (p' ⁻¹ᵁ V)
    (sectionUnitOn p' ((pullback b).obj N) V (p' ⁻¹ᵁ V) le_rfl t)) hκ
  have hs := sectionUnitOn_square b p' p a w N U V (p ⁻¹ᵁ U)
    (p' ⁻¹ᵁ V) hv le_rfl le_rfl hw s
  have ht : ∀ {W Z : Scheme.{0}} (f : W ⟶ Z) (K : W.Modules)
      (O : Z.Opens) (z : Γ(K, f ⁻¹ᵁ O)),
      ((pullbackPushforwardAdjunction f).counit.app K).app (f ⁻¹ᵁ O)
        (sectionUnitOn f ((pushforward f).obj K) O (f ⁻¹ᵁ O) le_rfl z) = z := by
    intro W Z f K O z
    have htri := congrArg (fun φ => φ.app O z)
      ((pullbackPushforwardAdjunction f).right_triangle_components K)
    change ((pullbackPushforwardAdjunction f).counit.app K).app (f ⁻¹ᵁ O)
      (((pullbackPushforwardAdjunction f).unit.app ((pushforward f).obj K)).app O z) = z at htri
    exact (congrArg (((pullbackPushforwardAdjunction f).counit.app K).app (f ⁻¹ᵁ O))
      (sectionUnitOn_full f ((pushforward f).obj K) O z)).trans htri
  change ((pullbackPushforwardAdjunction p').counit.app ((pullback a).obj M)).app (p' ⁻¹ᵁ V)
    (((pullback p').map k).app (p' ⁻¹ᵁ V) _) =
      ((pullback a).map (A.counit.app M)).app (p' ⁻¹ᵁ V)
        (((pullbackComp a p).inv.app N).app (p' ⁻¹ᵁ V)
          (((pullbackCongr w).hom.app N).app (p' ⁻¹ᵁ V)
            (((pullbackComp p' b).hom.app N).app (p' ⁻¹ᵁ V) _))) at hk
  let q := sectionUnitOn a ((pullback p).obj N) (p ⁻¹ᵁ U) (p' ⁻¹ᵁ V) hw
    (sectionUnitOn p N U (p ⁻¹ᵁ U) le_rfl s)
  have hc := congrArg (fun φ => φ.app (p' ⁻¹ᵁ V) q) (Iso.hom_inv_id_app (pullbackComp a p) N)
  change ((pullbackComp a p).inv.app N).app (p' ⁻¹ᵁ V)
    (((pullbackComp a p).hom.app N).app (p' ⁻¹ᵁ V) q) = q at hc
  have hright :=
    congrArg (fun z => ((pullback a).map (A.counit.app M)).app (p' ⁻¹ᵁ V)
      (((pullbackComp a p).inv.app N).app (p' ⁻¹ᵁ V) z)) hs
  have hq :=
    congrArg (((pullback a).map (A.counit.app M)).app (p' ⁻¹ᵁ V)) hc
  have ha := sectionUnitOn_naturality a (A.counit.app M) (p ⁻¹ᵁ U) (p' ⁻¹ᵁ V) hw
    (sectionUnitOn p N U (p ⁻¹ᵁ U) le_rfl s)
  have hz := congrArg (sectionUnitOn a M (p ⁻¹ᵁ U) (p' ⁻¹ᵁ V) hw) (ht p M U s)
  have hleft := congrArg
    (((pullbackPushforwardAdjunction p').counit.app ((pullback a).obj M)).app (p' ⁻¹ᵁ V))
    (sectionUnitOn_naturality p' k V (p' ⁻¹ᵁ V) le_rfl t)
  exact ((hleft.trans (ht p' ((pullback a).obj M) V (k.app V t))).symm.trans hk).trans
    (hright.trans (hq.trans (ha.trans hz)))

set_option maxHeartbeats 400000 in
private theorem chart_tensor_coordinates {X Y : Scheme.{0}} (f : X ⟶ Y)
    (M : Y.Modules) [M.IsQuasicoherent] (U : Y.Opens) (V : X.Opens)
    (hU : IsAffineOpen U) (hV : IsAffineOpen V) (h : V ≤ f ⁻¹ᵁ U) :
    letI : Algebra Γ(Y, U) Γ(X, V) := (f.appLE U V h).hom.toAlgebra
    ∃ e : Γ(X, V) ⊗[Γ(Y, U)] Γ(M, U) ≃ₗ[Γ(X, V)] Γ((pullback f).obj M, V),
      ∀ s : Γ(M, U), e (1 ⊗ₜ[Γ(Y, U)] s) = sectionUnitOn f M U V h s := by
  let R := Γ(Y, U)
  let S := Γ(X, V)
  let ε := f.appLE U V h
  letI : Algebra R S := ε.hom.toAlgebra
  let P := (pullback f).obj M
  let M₀ := (pullback hU.fromSpec).obj M
  letI : M₀.IsQuasicoherent := affineChartPullback_quasicoherent M U hU
  let eU := affineChartSectionsEquiv M U hU
  let eV := LinearEquiv.ofBijective (affineChartSections P V hV)
    (affineChartSections_bijective P V hV)
  have w : hV.fromSpec ≫ f = Spec.map ε ≫ hU.fromSpec :=
    (IsAffineOpen.SpecMap_appLE_fromSpec f hU hV h).symm
  let eP := (pullbackComp hV.fromSpec f).app M ≪≫
    (pullbackCongr w).app M ≪≫ ((pullbackComp (Spec.map ε) hU.fromSpec).app M).symm
  let eC := ((moduleSpecΓFunctor (R := S)).mapIso eP).toLinearEquiv
  let eT := affineModuleTensorEquiv R S ε M₀
  refine ⟨(AlgebraTensorModule.congr (LinearEquiv.refl S S) eU).trans
    (eT.symm.trans (eC.symm.trans eV.symm)), ?_⟩
  intro z
  change eV.symm (eC.symm (eT.symm
    (AlgebraTensorModule.congr (LinearEquiv.refl S S) eU (1 ⊗ₜ[R] z)))) = _
  apply eV.symm_apply_eq.mpr
  apply eC.symm_apply_eq.mpr
  rw [AlgebraTensorModule.congr_tmul]
  change eT.symm (1 ⊗ₜ[R] eU z) = _
  apply eT.injective
  rw [LinearEquiv.apply_symm_apply]
  have hh := sectionUnitOn_square f hV.fromSpec hU.fromSpec (Spec.map ε) w M
    U V ⊤ ⊤ h (affineChart_preimage U hU).ge (affineChart_preimage V hV).ge le_top z
  let j := (pullbackComp (Spec.map ε) hU.fromSpec).hom.app M
  have he : eP.hom ≫ j =
      (pullbackComp hV.fromSpec f).hom.app M ≫ (pullbackCongr w).hom.app M := by
    simp only [eP, j, Iso.trans_hom, Iso.symm_hom, Iso.app_hom, Iso.app_inv,
      Category.assoc, Iso.inv_hom_id_app, Category.comp_id]
  have hx := congrArg (fun k => k.app ⊤ (affineChartSections P V hV
    (sectionUnitOn f M U V h z))) he
  have hu : sectionUnitOn (Spec.map ε) M₀ ⊤ ⊤ le_top (eU z) =
      ((pullbackPushforwardAdjunction (Spec.map ε)).unit.app M₀).app ⊤ (eU z) :=
    sectionUnitOn_full (Spec.map ε) M₀ ⊤ (eU z)
  have hsec : eC (eV (sectionUnitOn f M U V h z)) =
      ((pullbackPushforwardAdjunction (Spec.map ε)).unit.app M₀).app ⊤ (eU z) := by
    apply (ConcreteCategory.bijective_of_isIso (j.app ⊤)).injective
    change j.app ⊤ (eP.hom.app ⊤ (affineChartSections P V hV
      (sectionUnitOn f M U V h z))) = _
    change j.app ⊤ (eP.hom.app ⊤ _) =
      ((pullbackCongr w).hom.app M).app ⊤
        (((pullbackComp hV.fromSpec f).hom.app M).app ⊤
          (affineChartSections P V hV (sectionUnitOn f M U V h z))) at hx
    exact hx.trans (hh.trans (congrArg (j.app ⊤) hu))
  rw [hsec]
  exact (affineModuleTensorEquiv_unit R S ε M₀ (eU z)).symm

set_option maxHeartbeats 400000 in
private theorem comparison_on_affine_chart {X Y X' Y' : Scheme.{0}}
    (p : X ⟶ Y) (p' : X' ⟶ Y') (a : X' ⟶ X) (b : Y' ⟶ Y)
    [IsAffineHom p] (h : IsPullback p' a b p)
    (M : X.Modules) [M.IsQuasicoherent] (U : Y.Opens) (V : Y'.Opens)
    (hU : IsAffineOpen U) (hV : IsAffineOpen V) (hv : V ≤ b ⁻¹ᵁ U) :
    Function.Bijective ((pushforwardBaseChangeMap p p' a b h.w M).app V) := by
  let W := p ⁻¹ᵁ U
  let W' := p' ⁻¹ᵁ V
  have hw : W' ≤ a ⁻¹ᵁ W := by
    change p' ⁻¹ᵁ V ≤ a ⁻¹ᵁ p ⁻¹ᵁ U
    rw [← Scheme.Hom.comp_preimage, ← h.w, Scheme.Hom.comp_preimage]
    exact ((Opens.map p'.base).map (homOfLE hv)).le
  have hW' : W' = a ⁻¹ᵁ W ⊓ p' ⁻¹ᵁ V := (inf_eq_right.mpr hw).symm
  let R := Γ(Y, U)
  let S := Γ(Y', V)
  let T := Γ(X, W)
  let D := Γ(X', W')
  letI : Algebra R S := (b.appLE U V hv).hom.toAlgebra
  letI : Algebra R T := (p.app U).hom.toAlgebra
  letI : Algebra T D := (a.appLE W W' hw).hom.toAlgebra
  letI : Algebra S D := (p'.app V).hom.toAlgebra
  letI : Algebra R D := ((algebraMap S D).comp (algebraMap R S)).toAlgebra
  letI : IsScalarTower R S D := IsScalarTower.of_algebraMap_eq' rfl
  have hpush := (isIso_pushoutSection_iff h.flip hv (show W ≤ p ⁻¹ᵁ U from le_rfl) hW').mp
    (isIso_pushoutSection_of_isAffineOpen h.flip hv le_rfl hW' hU hV (hU.preimage p))
  have hpush' : IsPushout (p.app U) (b.appLE U V hv) (a.appLE W W' hw) (p'.app V) := by
    rw [← p.appLE_eq_app (U := U), ← p'.appLE_eq_app (U := V)]
    exact hpush
  letI : IsScalarTower R T D := IsScalarTower.of_algebraMap_eq' (by
    exact congrArg CommRingCat.Hom.hom hpush'.w.symm)
  letI : Algebra.IsPushout R S T D := CommRingCat.isPushout_iff_isPushout.mp hpush'.flip
  haveI : IsAffineHom p' := MorphismProperty.of_isPullback h.flip inferInstance
  let N := (pushforward p).obj M
  letI : N.IsQuasicoherent := isQuasicoherent_affinePushforward p M
  obtain ⟨e₁, he₁⟩ := chart_tensor_coordinates b N U V hU hV hv
  obtain ⟨e₂, he₂⟩ := chart_tensor_coordinates a M W W' (hU.preimage p) (hV.preimage p') hw
  letI : Module R Γ(M, W) := Module.compHom Γ(M, W) (p.app U).hom
  letI : IsScalarTower R T Γ(M, W) := IsScalarTower.of_compHom R T Γ(M, W)
  let e₃ := (Algebra.IsPushout.cancelBaseChange R S T D Γ(M, W)).symm
  let P := (pullback a).obj M
  letI : Module S Γ(P, W') := Module.compHom Γ(P, W') (p'.app V).hom
  letI : IsScalarTower S D Γ(P, W') := IsScalarTower.of_compHom S D Γ(P, W')
  let e := e₃.trans (e₂.restrictScalars S)
  let k := ((pushforwardBaseChangeMap p p' a b h.w M).val.app (op V)).hom
  let K := k.comp e₁.toLinearMap
  have he : K = e.toLinearMap := by
    apply LinearMap.ext
    intro x
    change K x = e x
    induction x using TensorProduct.induction_on with
    | zero => exact K.map_zero.trans e.map_zero.symm
    | add x y hx hy =>
      exact (K.map_add x y).trans ((congrArg₂ (· + ·) hx hy).trans (e.map_add x y).symm)
    | tmul r z =>
      have ht : r ⊗ₜ[R] z = r • (1 ⊗ₜ[R] z) := by
        rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one]
      have he₃ := Algebra.IsPushout.cancelBaseChange_symm_tmul R S T D Γ(M, W) (1 : S) z
      simp only [map_one] at he₃
      have hunit : K (1 ⊗ₜ[R] z) = e (1 ⊗ₜ[R] z) :=
        (congrArg (fun x => k x) (he₁ z)).trans
          ((comparison_on_units p p' a b h.w M U V hv hw z).trans
            ((congrArg (fun x => e₂ x) he₃).trans (he₂ z)).symm)
      exact (congrArg (fun x => K x) ht).trans
        ((K.map_smul r (1 ⊗ₜ[R] z)).trans
          ((congrArg (r • ·) hunit).trans
            ((e.map_smul r (1 ⊗ₜ[R] z)).symm.trans (congrArg (fun x => e x) ht.symm))))
  change Function.Bijective (fun z => k z)
  have hk : Function.Bijective K := by
    rw [he]
    exact e.bijective
  have hfun : (fun z => k z) = K ∘ e₁.symm := by
    funext z
    exact congrArg (fun x => k x) (e₁.apply_symm_apply z).symm
  rw [hfun]
  exact hk.comp e₁.symm.bijective

set_option maxHeartbeats 400000 in
theorem pushforwardBaseChangeMap_isIso_of_affine_aux
    {X Y X' Y' : Scheme.{0}}
    (p : X ⟶ Y) (p' : X' ⟶ Y') (a : X' ⟶ X) (b : Y' ⟶ Y)
    [IsAffineHom p] (h : IsPullback p' a b p)
    (M : X.Modules) (hM : M.IsQuasicoherent) :
    IsIso (pushforwardBaseChangeMap p p' a b h.w M) := by
  letI := hM
  let k := pushforwardBaseChangeMap p p' a b h.w M
  let C := {V : Y'.Opens | IsAffineOpen V ∧ ∃ U : Y.Opens, IsAffineOpen U ∧ V ≤ b ⁻¹ᵁ U}
  have hC : Opens.IsBasis C := by
    apply Opens.isBasis_iff_nbhd.mpr
    intro V x hx
    obtain ⟨U, hU, hbx, _⟩ := Opens.isBasis_iff_nbhd.mp Y.isBasis_affineOpens
      (Opens.mem_top (b x))
    obtain ⟨W, hW, hxW, hWV⟩ := Opens.isBasis_iff_nbhd.mp Y'.isBasis_affineOpens
      (show x ∈ V ⊓ b ⁻¹ᵁ U from ⟨hx, hbx⟩)
    exact ⟨W, ⟨hW, U, hU, hWV.trans inf_le_right⟩, hxW, hWV.trans inf_le_left⟩
  haveI : IsIso ((SheafOfModules.toSheaf Y'.ringCatSheaf).map k) := by
    apply TopCat.Sheaf.isIso_iff_isIso_basis (B := fun V : C => V.1)
      (by simpa only [Subtype.range_coe_subtype, Set.setOf_mem_eq] using hC)
    intro V
    obtain ⟨hV, U, hU, hv⟩ := V.property
    exact (ConcreteCategory.isIso_iff_bijective _).mpr
      (comparison_on_affine_chart p p' a b h M U V.1 hU hV hv)
  haveI : IsIso ((toPresheaf Y').map k) :=
    inferInstanceAs (IsIso ((sheafToPresheaf _ _).map
      ((SheafOfModules.toSheaf Y'.ringCatSheaf).map k)))
  exact isIso_of_reflects_iso k (toPresheaf Y')

set_option maxHeartbeats 400000 in
private theorem pushforwardBaseChangeMap_comp
    {X Y X' Y' Z Z' : Scheme.{0}}
    (p : X ⟶ Y) (p' : X' ⟶ Y') (a : X' ⟶ X) (b : Y' ⟶ Y)
    (w : p' ≫ b = a ≫ p) (i : Z ⟶ X) (i' : Z' ⟶ X') (c : Z' ⟶ Z)
    (v : i' ≫ a = c ≫ i)
    (u : (i' ≫ p') ≫ b = c ≫ (i ≫ p)) (L : Z.Modules) :
    (pullback b).map ((pushforwardComp i p).hom.app L) ≫
        pushforwardBaseChangeMap (i ≫ p) (i' ≫ p') c b u L =
      pushforwardBaseChangeMap p p' a b w ((pushforward i).obj L) ≫
        (pushforward p').map (pushforwardBaseChangeMap i i' c a v L) ≫
        (pushforwardComp i' p').hom.app ((pullback c).obj L) := by
  let A := pullbackPushforwardAdjunction p
  let B := pullbackPushforwardAdjunction p'
  let C := pullbackPushforwardAdjunction i
  let D := pullbackPushforwardAdjunction i'
  let E := pullbackPushforwardAdjunction (i ≫ p)
  let F := pullbackPushforwardAdjunction (i' ≫ p')
  let S := pullbackSquare (i ≫ p) (i' ≫ p') c b u
  let T := pullbackSquare p p' a b w
  let U := pullbackSquare i i' c a v
  have hpaste := congrArg (fun t => mateEquiv (A.comp C) F t)
    (pullbackSquare_paste p p' a b i i' c w v u)
  have hl := conjugateEquiv_mateEquiv_vcomp (A.comp C) E F (pullbackComp i p).inv S
  have hr := mateEquiv_conjugateEquiv_vcomp (A.comp C) (B.comp D) F
    (TwoSquare.vComp T U) (pullbackComp i' p').inv
  have he := (hl.symm.trans hpaste).trans hr
  rw [mateEquiv_hcomp A B C D T U] at he
  simp only [A, B, C, D, E, F, conjugateEquiv_pullbackComp_inv] at he
  have hLpaste := NatTrans.congr_app he L
  simp only [TwoSquare.whiskerTop_app, TwoSquare.whiskerBottom_app, TwoSquare.hComp_app,
    Functor.comp_obj, Functor.comp_map, S, T, U, mate_pullbackSquare, Category.assoc] at hLpaste
  exact hLpaste

/-- Base change for an affine direct image implies base change for the composite projection.
Source: Stacks Project (2026), Lemma 30.5.1 (Tag 02KG), with pasting of adjunction mates (checked against source). -/
theorem pushforwardBaseChangeMap_isIso_composite_of_affine
    {X Y X' Y' Z Z' : Scheme.{0}}
    (p : X ⟶ Y) (p' : X' ⟶ Y') (a : X' ⟶ X) (b : Y' ⟶ Y)
    (w : p' ≫ b = a ≫ p) (i : Z ⟶ X) (i' : Z' ⟶ X') (c : Z' ⟶ Z)
    [IsAffineHom i] (hi : IsPullback i' c a i) (L : Z.Modules) (hL : L.IsQuasicoherent)
    (u : (i' ≫ p') ≫ b = c ≫ (i ≫ p))
    (h : IsIso (pushforwardBaseChangeMap p p' a b w ((pushforward i).obj L))) :
    IsIso (pushforwardBaseChangeMap (i ≫ p) (i' ≫ p') c b u L) := by
  letI := h
  letI := pushforwardBaseChangeMap_isIso_of_affine_aux i i' c a hi L hL
  haveI : IsIso ((pullback b).map ((pushforwardComp i p).hom.app L) ≫
      pushforwardBaseChangeMap (i ≫ p) (i' ≫ p') c b u L) := by
    rw [pushforwardBaseChangeMap_comp p p' a b w i i' c hi.w u L]
    infer_instance
  exact IsIso.of_isIso_comp_left ((pullback b).map ((pushforwardComp i p).hom.app L)) _

#print axioms pushforwardBaseChangeMap_isIso_composite_of_affine

theorem pushforwardBaseChangeMap_isIso_of_affine_composite_aux
    {X Y X' Y' : Scheme.{0}}
    (p : X ⟶ Y) (p' : X' ⟶ Y') (a : X' ⟶ X) (b : Y' ⟶ Y)
    (w : p' ≫ b = a ≫ p) (N : X.Modules)
    {Z Z' : Scheme.{0}} (i : Z ⟶ X) (i' : Z' ⟶ X') (c : Z' ⟶ Z)
    [IsAffineHom i] (hi : IsPullback i' c a i)
    (L : Z.Modules) (hL : L.IsQuasicoherent)
    (e : N ≅ (Scheme.Modules.pushforward i).obj L)
    (hcomp : IsIso (pushforwardBaseChangeMap (i ≫ p) (i' ≫ p') c b
      (by rw [Category.assoc, w, ← Category.assoc, hi.w, Category.assoc]) L)) :
    IsIso (pushforwardBaseChangeMap p p' a b w N) := by
  let A := pullbackPushforwardAdjunction p
  let B := pullbackPushforwardAdjunction p'
  have hLpaste := pushforwardBaseChangeMap_comp p p' a b w i i' c hi.w
    (by rw [Category.assoc, w, ← Category.assoc, hi.w, Category.assoc]) L
  letI := hcomp
  letI := pushforwardBaseChangeMap_isIso_of_affine_aux i i' c a hi L hL
  haveI : IsIso (pushforwardBaseChangeMap p p' a b w ((pushforward i).obj L) ≫
      (pushforward p').map (pushforwardBaseChangeMap i i' c a hi.w L) ≫
      (pushforwardComp i' p').hom.app ((pullback c).obj L)) := by
    rw [← hLpaste]
    infer_instance
  letI : IsIso (pushforwardBaseChangeMap p p' a b w ((pushforward i).obj L)) :=
    IsIso.of_isIso_comp_right (pushforwardBaseChangeMap p p' a b w ((pushforward i).obj L))
      ((pushforward p').map (pushforwardBaseChangeMap i i' c a hi.w L) ≫
        (pushforwardComp i' p').hom.app ((pullback c).obj L))
  let K := mateEquiv A B (pullbackSquare p p' a b w)
  have hn := K.naturality e.hom
  simp only [K, A, B, Functor.comp_map, mate_pullbackSquare] at hn
  haveI : IsIso (pushforwardBaseChangeMap p p' a b w N ≫
      (pushforward p').map ((pullback a).map e.hom)) := by
    rw [← hn]
    infer_instance
  exact IsIso.of_isIso_comp_right (pushforwardBaseChangeMap p p' a b w N)
    ((pushforward p').map ((pullback a).map e.hom))

end AlgebraicGeometry.Scheme.Modules
