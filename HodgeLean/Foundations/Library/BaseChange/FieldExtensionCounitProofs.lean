module

public import HodgeLean.Foundations.Library.BaseChange.PushforwardBaseChangeClosedImmersion

import HodgeLean.Foundations.Library.BaseChange.AffineSectionBaseChange
import HodgeLean.Foundations.Library.BaseChange.ResidueFibreSections
import HodgeLean.Foundations.Library.BaseChange.SectionUnitSquare
import Mathlib.Topology.Sheaves.SheafCondition.Sites

/-! The degree-zero comparison and its counit mate for field transfer. -/

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace
open HodgeLean.Foundations.Library.BaseChange
open scoped TensorProduct

universe u

namespace AlgebraicGeometry.Scheme.Modules.FieldExtensionCounitProofs

private theorem app_sectionUnitOn_naturality {X Y : Scheme.{u}} (f : X ⟶ Y)
    {M N : Y.Modules} (g : M ⟶ N) (U : Y.Opens) (V : X.Opens)
    (h : V ≤ f ⁻¹ᵁ U) (s : Γ(M, U)) :
    ((Scheme.Modules.pullback f).map g).app V (sectionUnitOn f M U V h s) =
      sectionUnitOn f N U V h (g.app U s) := by
  let adj := Scheme.Modules.pullbackPushforwardAdjunction f
  have hu := congrArg (fun k : M ⟶ (Scheme.Modules.pushforward f).obj
      ((Scheme.Modules.pullback f).obj N) => k.app U s) (adj.unit_naturality g)
  have hr := congrArg (fun k => k ((adj.unit.app M).app U s))
    (((Scheme.Modules.pullback f).map g).mapPresheaf.naturality (homOfLE h).op)
  change ((Scheme.Modules.pullback f).map g).app V
      (((Scheme.Modules.pullback f).obj M).presheaf.map (homOfLE h).op
        ((adj.unit.app M).app U s)) =
    ((Scheme.Modules.pullback f).obj N).presheaf.map (homOfLE h).op
      (((Scheme.Modules.pullback f).map g).app (f ⁻¹ᵁ U) ((adj.unit.app M).app U s)) at hr
  exact hr.trans (congrArg
    (fun t => ((Scheme.Modules.pullback f).obj N).presheaf.map (homOfLE h).op t)
    hu)

private theorem sectionUnitOn_full {X Y : Scheme.{u}} (f : X ⟶ Y)
    (M : Y.Modules) (U : Y.Opens) (s : Γ(M, U)) :
    sectionUnitOn f M U (f ⁻¹ᵁ U) le_rfl s =
      ((Scheme.Modules.pullbackPushforwardAdjunction f).unit.app M).app U s :=
  congrArg (fun g => g (((Scheme.Modules.pullbackPushforwardAdjunction f).unit.app M).app U s))
    (((Scheme.Modules.pullback f).obj M).presheaf.map_id _)

private theorem chartPreimageLe
    {X Y X' Y' : Scheme.{u}}
    (p : X ⟶ Y) (p' : X' ⟶ Y') (a : X' ⟶ X) (b : Y' ⟶ Y)
    (w : p' ≫ b = a ≫ p) (U : Y.Opens) (V : Y'.Opens) (h : V ≤ b ⁻¹ᵁ U) :
    p' ⁻¹ᵁ V ≤ a ⁻¹ᵁ (p ⁻¹ᵁ U) :=
  (p'.preimage_mono h).trans (le_of_eq
    (congrArg (fun k : X' ⟶ Y => k ⁻¹ᵁ U) w))

private theorem comparison_sectionUnitOn
    {X Y X' Y' : Scheme.{u}}
    (p : X ⟶ Y) (p' : X' ⟶ Y') (a : X' ⟶ X) (b : Y' ⟶ Y)
    (w : p' ≫ b = a ≫ p) (N : X.Modules)
    (U : Y.Opens) (V : Y'.Opens) (h : V ≤ b ⁻¹ᵁ U)
    (s : Γ((Scheme.Modules.pushforward p).obj N, U)) :
    (pushforwardBaseChangeMap p p' a b w N).app V
      (sectionUnitOn b ((Scheme.Modules.pushforward p).obj N) U V h s) =
      sectionUnitOn a N (p ⁻¹ᵁ U) (p' ⁻¹ᵁ V)
        (chartPreimageLe p p' a b w U V h) s := by
  let E := (Scheme.Modules.pushforward p).obj N
  let B := (Scheme.Modules.pullback b).obj E
  let adj := Scheme.Modules.pullbackPushforwardAdjunction p
  let adj' := Scheme.Modules.pullbackPushforwardAdjunction p'
  let e := (Scheme.Modules.pullbackComp p' b).app E ≪≫
    (Scheme.Modules.pullbackCongr w).app E ≪≫
    ((Scheme.Modules.pullbackComp a p).app E).symm
  let c := adj.counit.app N
  let t := e.hom ≫ (Scheme.Modules.pullback a).map c
  let D := (Scheme.Modules.pullback a).obj N
  let z := sectionUnitOn b E U V h s
  let W := p' ⁻¹ᵁ V
  let P := p ⁻¹ᵁ U
  let k := chartPreimageLe p p' a b w U V h
  have hsq := sectionUnitOn_square b p' p a w E U V P W h le_rfl le_rfl k s
  have hh : e.hom.app W (sectionUnitOn p' B V W le_rfl z) =
      sectionUnitOn a ((Scheme.Modules.pullback p).obj E) P W k
        (sectionUnitOn p E U P le_rfl s) := by
    apply (ConcreteCategory.bijective_of_isIso
      (((Scheme.Modules.pullbackComp a p).hom.app E).app W)).injective
    have he : e.hom ≫ (Scheme.Modules.pullbackComp a p).hom.app E =
        (Scheme.Modules.pullbackComp p' b).hom.app E ≫
          (Scheme.Modules.pullbackCongr w).hom.app E := by
      simp only [e, Iso.trans_hom, Iso.symm_hom, Iso.app_hom, Iso.app_inv,
        Category.assoc, Iso.inv_hom_id_app, Category.comp_id]
    exact (congrArg (fun g => g.app W (sectionUnitOn p' B V W le_rfl z)) he).trans hsq
  have hc : c.app P (sectionUnitOn p E U P le_rfl s) = s := by
    have ht := congrArg (fun g : E ⟶ E => g.app U s) (adj.right_triangle_components N)
    rw [sectionUnitOn_full]
    exact ht
  have hf : (pushforwardBaseChangeMap p p' a b w N).app V z =
      t.app W (sectionUnitOn p' B V W le_rfl z) := by
    change (adj'.homEquiv B D t).app V z = _
    rw [Adjunction.homEquiv_unit, sectionUnitOn_full]
    rfl
  change (pushforwardBaseChangeMap p p' a b w N).app V z =
    sectionUnitOn a N P W k s
  rw [hf]
  change ((Scheme.Modules.pullback a).map c).app W
      (e.hom.app W (sectionUnitOn p' B V W le_rfl z)) =
    sectionUnitOn a N P W k s
  rw [hh]
  have hn := app_sectionUnitOn_naturality a c P W k (sectionUnitOn p E U P le_rfl s)
  exact hn.trans (congrArg (sectionUnitOn a N P W k) hc)

private theorem constToPresheaf_comp_app {R : Type u} [CommRing R] {X Z : Scheme.{u}}
    (f : X ⟶ Spec (.of R)) (i : Z ⟶ X) (U : X.Opens) :
    (i ≫ f).constToPresheaf.app (Opposite.op (i ⁻¹ᵁ U)) =
      f.constToPresheaf.app (Opposite.op U) ≫ i.app U := by
  have key : (i ≫ f).appLE ⊤ (i ⁻¹ᵁ U) le_top = f.appLE ⊤ U le_top ≫ i.app U := by
    rw [Scheme.Hom.app_eq_appLE]
    exact (Scheme.Hom.appLE_comp_appLE i f ⊤ U (i ⁻¹ᵁ U) le_top le_rfl).symm
  change (Scheme.ΓSpecIso (CommRingCat.of R)).inv ≫ (i ≫ f).appLE ⊤ (i ⁻¹ᵁ U) le_top =
    ((Scheme.ΓSpecIso (CommRingCat.of R)).inv ≫ f.appLE ⊤ U le_top) ≫ i.app U
  rw [key, Category.assoc]

/-- Sections of a pushforward over the base are the sections upstairs over the
base through the composite: the identity on elements, `R`-linear because the
base acts on `Γ(U, i_* N) = Γ(i⁻¹ U, N)` through `i ≫ f`.
Source: Hartshorne, Algebraic Geometry, GTM 52 (1977), II §1 (definition of the
direct image sheaf, `(i_* N)(U) = N(i⁻¹ U)`). -/
private def pushforwardTopSectionEquiv {R : Type u} [CommRing R] {X : Scheme.{u}}
    (p : X ⟶ Spec (.of R)) (N : X.Modules) :
    sectionModuleOverBase p N ⊤ ≃ₗ[R]
      sectionModuleOverBase (𝟙 (Spec (.of R))) ((pushforward p).obj N) ⊤ where
  toFun x := x
  invFun x := x
  map_add' _ _ := rfl
  map_smul' r x := by
    have h := constToPresheaf_comp_app (𝟙 (Spec (.of R))) p ⊤
    rw [Category.comp_id] at h
    exact congrArg (fun φ : CommRingCat.of R ⟶ Γ(X, ⊤) =>
      (φ.hom r) • (show Γ(N, ⊤) from x)) h
  left_inv _ := rfl
  right_inv _ := rfl

private theorem isIso_of_global_sections_on_subsingleton {Z : Scheme.{u}} [Subsingleton Z]
    {P Q : Z.Modules} (m : P ⟶ Q)
    (h : Function.Bijective (m.val.app (op ⊤)).hom) : IsIso m := by
  let B : Unit → Z.Opens := fun _ => ⊤
  have hB : Opens.IsBasis (Set.range B) := by
    apply Opens.isBasis_iff_nbhd.mpr
    intro W x hx
    exact ⟨⊤, ⟨(), rfl⟩, Opens.mem_top x, fun z _ => (Subsingleton.elim x z) ▸ hx⟩
  haveI : IsIso ((SheafOfModules.toSheaf Z.ringCatSheaf).map m) := by
    apply TopCat.Sheaf.isIso_iff_isIso_basis (B := B) hB
    intro _
    exact (ConcreteCategory.isIso_iff_bijective _).mpr h
  haveI : IsIso ((Scheme.Modules.toPresheaf Z).map m) :=
    inferInstanceAs (IsIso ((sheafToPresheaf _ _).map
      ((SheafOfModules.toSheaf Z.ringCatSheaf).map m)))
  exact isIso_of_reflects_iso m (Scheme.Modules.toPresheaf _)

/-- Identify the canonical pushforward comparison using degree-zero flat base change. -/
theorem pushforwardBaseChangeMap_isIso_fieldExtension_aux
    {K L : Type u} [Field K] [Field L] [Algebra K L]
    {X XL : Scheme.{u}} (p : X ⟶ Spec (.of K)) (pL : XL ⟶ Spec (.of L))
    (a : XL ⟶ X) (sq : IsPullback a pL p (Spec.map (CommRingCat.ofHom (algebraMap K L))))
    [QuasiCompact p] [QuasiSeparated p] (M : X.Modules) [M.IsQuasicoherent] :
    IsIso (pushforwardBaseChangeMap p pL a (Spec.map (CommRingCat.ofHom (algebraMap K L)))
      sq.w.symm M) := by
  let b := Spec.map (CommRingCat.ofHom (algebraMap K L))
  let i := 𝟙 (Spec (.of K))
  let iL := 𝟙 (Spec (.of L))
  let E := (pushforward p).obj M
  let β := pushforwardBaseChangeMap p pL a b sq.w.symm M
  letI : E.IsQuasicoherent := pushforward_isQuasicoherent_of_qcqs p M
  let H : IsPullback b iL i b := IsPullback.id_vert b
  let e := geometricSectionComparison i iL b H.w E ⊤
  have he : Function.Bijective e :=
    affine_geometricSectionComparison_bijective i iL b H E ⊤ (isAffineOpen_top _)
  let t := geometricSectionComparison p pL a sq.w M ⊤
  have ht : Function.Bijective t := qcqsSections_flatBaseChange_bijective p pL a sq M ⊤
    (isCompact_top_of_quasiCompact p) (isQuasiSeparated_top_of_quasiSeparated p)
  let transport := pushforwardTopSectionEquiv p M
  let transportL := pushforwardTopSectionEquiv pL ((pullback a).obj M)
  let d := TensorProduct.AlgebraTensorModule.congr (LinearEquiv.refl L L) transport
  let k : sectionModuleOverBase iL ((pullback b).obj E) ⊤ →ₗ[L]
      sectionModuleOverBase iL ((pushforward pL).obj ((pullback a).obj M)) ⊤ :=
    (toOModulePresheafHom iL β).app ⊤
  letI : Module K (sectionModuleOverBase iL ((pushforward pL).obj ((pullback a).obj M)) ⊤) :=
    Module.compHom _ (algebraMap K L)
  haveI : IsScalarTower K L
      (sectionModuleOverBase iL ((pushforward pL).obj ((pullback a).obj M)) ⊤) :=
    IsScalarTower.of_compHom K L _
  have hk : k.comp (e.comp d.toLinearMap) = transportL.toLinearMap.comp t := by
    apply TensorProduct.AlgebraTensorModule.ext
    intro r s
    change k (e (d (r ⊗ₜ[K] s))) = transportL (t (r ⊗ₜ[K] s))
    have hd : d (r ⊗ₜ[K] s) = r ⊗ₜ[K] transport s :=
      TensorProduct.AlgebraTensorModule.congr_tmul _ _ _ _
    let x : sectionModuleOverBase iL ((pullback b).obj E) ⊤ :=
      ((pullbackPushforwardAdjunction b).unit.app E).app ⊤ (transport s)
    let y : sectionModuleOverBase pL ((pullback a).obj M) ⊤ :=
      ((pullbackPushforwardAdjunction a).unit.app M).app ⊤ s
    have hu : k x = transportL y := by
      change β.app ⊤ (((pullbackPushforwardAdjunction b).unit.app E).app ⊤ s) =
        ((pullbackPushforwardAdjunction a).unit.app M).app ⊤ s
      have hunit := comparison_sectionUnitOn p pL a b sq.w.symm M ⊤ ⊤ le_rfl
        (show Γ(E, ⊤) from s)
      have hbUnit := sectionUnitOn_full b E ⊤ (show Γ(E, ⊤) from s)
      have haUnit := sectionUnitOn_full a M ⊤ (show Γ(M, ⊤) from s)
      exact (congrArg (β.app ⊤) hbUnit).symm.trans (hunit.trans haUnit)
    calc
      k (e (d (r ⊗ₜ[K] s))) = k (r • x) :=
        congrArg k ((congrArg e hd).trans
          (geometricSectionComparison_tmul i iL b H.w E ⊤ r (transport s)))
      _ = r • k x := k.map_smul r x
      _ = r • transportL y := congrArg (r • ·) hu
      _ = transportL (r • y) := (transportL.map_smul r y).symm
      _ = transportL (t (r ⊗ₜ[K] s)) :=
        congrArg transportL (geometricSectionComparison_tmul p pL a sq.w M ⊤ r s).symm

  have hb : Function.Bijective (k ∘ e ∘ d) := by
    change Function.Bijective (k.comp (e.comp d.toLinearMap))
    rw [hk]
    exact transportL.bijective.comp ht
  exact isIso_of_global_sections_on_subsingleton β
    ((Function.Bijective.of_comp_iff k (he.comp d.bijective)).mp hb)

/-- Compose the counit mate identity with the inverse pullback composition comparison. -/
theorem pullback_counit_eq_baseChange_aux
    {X Y XL YL : Scheme.{u}} (p : X ⟶ Y) (pL : XL ⟶ YL)
    (a : XL ⟶ X) (b : YL ⟶ Y) (w : pL ≫ b = a ≫ p) (M : X.Modules) :
    (pullback a).map ((pullbackPushforwardAdjunction p).counit.app M) =
      (pullbackComp pL b ≪≫ pullbackCongr w ≪≫ (pullbackComp a p).symm).inv.app
          ((pushforward p).obj M) ≫
        (pullback pL).map (pushforwardBaseChangeMap p pL a b w M) ≫
        (pullbackPushforwardAdjunction pL).counit.app ((pullback a).obj M) := by
  let c := pullbackComp pL b ≪≫ pullbackCongr w ≪≫ (pullbackComp a p).symm
  have mate : (pullback pL).map (pushforwardBaseChangeMap p pL a b w M) ≫
      (pullbackPushforwardAdjunction pL).counit.app ((pullback a).obj M) =
      c.hom.app ((pushforward p).obj M) ≫
        (pullback a).map ((pullbackPushforwardAdjunction p).counit.app M) := by
    have hε : ((pullbackPushforwardAdjunction pL).homEquiv
        ((pullback b).obj ((pushforward p).obj M)) ((pullback a).obj M)).symm
          (pushforwardBaseChangeMap p pL a b w M) =
        (pullback pL).map (pushforwardBaseChangeMap p pL a b w M) ≫
          (pullbackPushforwardAdjunction pL).counit.app ((pullback a).obj M) := by
      simp only [Adjunction.homEquiv_counit]
    rw [← hε]
    exact Equiv.symm_apply_apply _ _
  change _ = c.inv.app ((pushforward p).obj M) ≫ _ ≫ _
  rw [mate, ← Category.assoc, c.inv_hom_id_app, Category.id_comp]

/-- Package the canonical comparison as a source isomorphism. -/
theorem pullback_counit_fieldExtension_aux {K L : Type u} [Field K] [Field L] [Algebra K L]
    {X XL : Scheme.{u}} (p : X ⟶ Spec (.of K)) (pL : XL ⟶ Spec (.of L)) (h : XL ⟶ X)
    (H : IsPullback h pL p (Spec.map (CommRingCat.ofHom (algebraMap K L))))
    [QuasiCompact p] [QuasiSeparated p] (M : X.Modules) [M.IsQuasicoherent] :
    ∃ e : (Scheme.Modules.pullback h).obj ((Scheme.Modules.pullback p).obj
        ((Scheme.Modules.pushforward p).obj M)) ≅
      (Scheme.Modules.pullback pL).obj ((Scheme.Modules.pushforward pL).obj
        ((Scheme.Modules.pullback h).obj M)),
      (Scheme.Modules.pullback h).map
          ((Scheme.Modules.pullbackPushforwardAdjunction p).counit.app M) =
        e.hom ≫ (Scheme.Modules.pullbackPushforwardAdjunction pL).counit.app
          ((Scheme.Modules.pullback h).obj M) := by
  let b := Spec.map (CommRingCat.ofHom (algebraMap K L))
  let c := pullbackComp pL b ≪≫ pullbackCongr H.w.symm ≪≫ (pullbackComp h p).symm
  haveI := pushforwardBaseChangeMap_isIso_fieldExtension_aux p pL h H M
  refine ⟨(c.app ((pushforward p).obj M)).symm ≪≫
    (pullback pL).mapIso (asIso (pushforwardBaseChangeMap p pL h b H.w.symm M)), ?_⟩
  exact pullback_counit_eq_baseChange_aux p pL h b H.w.symm M
#print axioms pushforwardBaseChangeMap_isIso_fieldExtension_aux
#print axioms pullback_counit_eq_baseChange_aux
#print axioms pullback_counit_fieldExtension_aux

end AlgebraicGeometry.Scheme.Modules.FieldExtensionCounitProofs
