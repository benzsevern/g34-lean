module

public import Mathlib.AlgebraicGeometry.Morphisms.Flat
public import Mathlib.AlgebraicGeometry.Morphisms.ClosedImmersion
public import HodgeLean.Foundations.Library.BaseChange.PushforwardBaseChangeClosedImmersion

import HodgeLean.Foundations.Library.BaseChange.PushforwardBaseChangeChartTensorProofs
import HodgeLean.Foundations.Library.BaseChange.AffinePushforwardLocalization
import HodgeLean.Foundations.Library.Hilbert.HilbertFibreIdentificationProofs
import HodgeLean.Ported.NYLL.SchemeTheory.Modules.Quasicoherent.QuasicoherentKernelGlobal

/-! # Flat pullback of a closed immersion restriction kernel -/

@[expose] public section

noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

universe u

namespace HodgeLean.Foundations.Library.BaseChange.ClosedImmersionKernelFlatBaseChangeProofs

open Scheme.Modules hiding pullback
open Opposite TopologicalSpace TensorProduct
open scoped TensorProduct
open HodgeLean.Foundations.Library.BaseChange
open HodgeLean.Foundations.Library.Hilbert.HilbertFibreIdentificationProofs
  (pullback_isQuasicoherent sectionLinearMap kernel_ι_app_injective exists_kernel_ι_app_eq)

private def affineComparison {X Y X' Y' : Scheme.{u}}
    (p : X ⟶ Y) (p' : X' ⟶ Y') (a : X' ⟶ X) (b : Y' ⟶ Y)
    (w : p' ≫ b = a ≫ p) (M : X.Modules) :
    (Scheme.Modules.pullback b).obj ((pushforward p).obj M) ⟶
      (pushforward p').obj ((Scheme.Modules.pullback a).obj M) :=
  let e := pullbackComp p' b ≪≫ pullbackCongr w ≪≫ (pullbackComp a p).symm
  ((pullbackPushforwardAdjunction p').homEquiv _ _)
    (e.hom.app ((pushforward p).obj M) ≫
      (Scheme.Modules.pullback a).map ((pullbackPushforwardAdjunction p).counit.app M))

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
    (affineComparison p p' a b w N).app V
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
  have hf : (affineComparison p p' a b w N).app V z =
      t.app W (sectionUnitOn p' B V W le_rfl z) := by
    change (adj'.homEquiv B D t).app V z = _
    rw [Adjunction.homEquiv_unit, sectionUnitOn_full]
    rfl
  change (affineComparison p p' a b w N).app V z =
    sectionUnitOn a N P W k s
  rw [hf]
  change ((Scheme.Modules.pullback a).map c).app W
      (e.hom.app W (sectionUnitOn p' B V W le_rfl z)) =
    sectionUnitOn a N P W k s
  rw [hh]
  have hn := app_sectionUnitOn_naturality a c P W k (sectionUnitOn p E U P le_rfl s)
  exact hn.trans (congrArg (sectionUnitOn a N P W k) hc)

private theorem comparison_on_affine_chart {X Y X' Y' : Scheme.{u}}
    (p : X ⟶ Y) (p' : X' ⟶ Y') (a : X' ⟶ X) (b : Y' ⟶ Y)
    [IsAffineHom p] (h : IsPullback p' a b p)
    (M : X.Modules) [M.IsQuasicoherent] (U : Y.Opens) (V : Y'.Opens)
    (hU : IsAffineOpen U) (hV : IsAffineOpen V) (hv : V ≤ b ⁻¹ᵁ U) :
    Function.Bijective ((affineComparison p p' a b h.w M).app V) := by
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
  let e₁ := PushforwardBaseChangeChartTensorProofs.chartTensorEquiv b N U hU V hV hv
  have he₁ := PushforwardBaseChangeChartTensorProofs.chartTensorEquiv_one_tmul b N U hU V hV hv
  let e₂ := PushforwardBaseChangeChartTensorProofs.chartTensorEquiv a M W (hU.preimage p) W' (hV.preimage p') hw
  have he₂ := PushforwardBaseChangeChartTensorProofs.chartTensorEquiv_one_tmul a M W (hU.preimage p) W' (hV.preimage p') hw
  letI : Module R Γ(M, W) := Module.compHom Γ(M, W) (p.app U).hom
  letI : IsScalarTower R T Γ(M, W) := IsScalarTower.of_compHom R T Γ(M, W)
  let e₃ := (Algebra.IsPushout.cancelBaseChange R S T D Γ(M, W)).symm
  let P := (Scheme.Modules.pullback a).obj M
  letI : Module S Γ(P, W') := Module.compHom Γ(P, W') (p'.app V).hom
  letI : IsScalarTower S D Γ(P, W') := IsScalarTower.of_compHom S D Γ(P, W')
  let e := e₃.trans (e₂.restrictScalars S)
  let k := ((affineComparison p p' a b h.w M).val.app (op V)).hom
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
          ((comparison_sectionUnitOn p p' a b h.w M U V hv z).trans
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
private theorem affineComparison_isIso_of_affine
    {X Y X' Y' : Scheme.{u}}
    (p : X ⟶ Y) (p' : X' ⟶ Y') (a : X' ⟶ X) (b : Y' ⟶ Y)
    [IsAffineHom p] (h : IsPullback p' a b p)
    (M : X.Modules) (hM : M.IsQuasicoherent) :
    IsIso (affineComparison p p' a b h.w M) := by
  letI := hM
  let k := affineComparison p p' a b h.w M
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

private theorem restrictionComparison {X X' Z Z' : Scheme.{u}} (i : Z ⟶ X) [IsAffineHom i]
    (i' : Z' ⟶ X') (c : Z' ⟶ Z) (a : X' ⟶ X) (h : IsPullback i' c a i) (M : X.Modules)
    [M.IsQuasicoherent] :
    ∃ e : (Scheme.Modules.pullback a).obj
        ((Scheme.Modules.pushforward i).obj ((Scheme.Modules.pullback i).obj M)) ≅
        (Scheme.Modules.pushforward i').obj
          ((Scheme.Modules.pullback i').obj ((Scheme.Modules.pullback a).obj M)),
      (Scheme.Modules.pullback a).map ((Scheme.Modules.pullbackPushforwardAdjunction i).unit.app M) ≫ e.hom =
        (Scheme.Modules.pullbackPushforwardAdjunction i').unit.app
          ((Scheme.Modules.pullback a).obj M) := by
  let adj := Scheme.Modules.pullbackPushforwardAdjunction i
  let adj' := Scheme.Modules.pullbackPushforwardAdjunction i'
  let N := (Scheme.Modules.pullback i).obj M
  haveI : N.IsQuasicoherent := pullback_isQuasicoherent i M
  let e := Scheme.Modules.pullbackComp i' a ≪≫ Scheme.Modules.pullbackCongr h.w ≪≫
    (Scheme.Modules.pullbackComp c i).symm
  let B := affineComparison i i' c a h.w N
  haveI : IsIso B := affineComparison_isIso_of_affine i i' c a h N
    inferInstance
  refine ⟨asIso B ≪≫ (Scheme.Modules.pushforward i').mapIso (e.app M).symm, ?_⟩
  let g := e.hom.app ((Scheme.Modules.pushforward i).obj N) ≫
    (Scheme.Modules.pullback c).map (adj.counit.app N)
  let k := e.inv.app M
  have key : (Scheme.Modules.pullback i').map ((Scheme.Modules.pullback a).map (adj.unit.app M)) ≫
      g ≫ k = 𝟙 _ := by
    have h1 := e.hom.naturality_assoc (adj.unit.app M)
      ((Scheme.Modules.pullback c).map (adj.counit.app N) ≫ e.inv.app M)
    dsimp only [Functor.comp_map] at h1
    refine h1.trans ?_
    rw [← Functor.map_comp_assoc]
    erw [adj.left_triangle_components M]
    erw [CategoryTheory.Functor.map_id, Category.id_comp]
    exact e.hom_inv_id_app M
  have L1 := adj'.homEquiv_naturality_left
    ((Scheme.Modules.pullback a).map (adj.unit.app M)) (g ≫ k)
  have L2 := adj'.homEquiv_naturality_right g k
  have L3 : (adj'.homEquiv _ _)
      (𝟙 ((Scheme.Modules.pullback i').obj ((Scheme.Modules.pullback a).obj M))) =
      adj'.unit.app ((Scheme.Modules.pullback a).obj M) :=
    adj'.homEquiv_id _
  calc (Scheme.Modules.pullback a).map (adj.unit.app M) ≫
        (asIso B ≪≫ (Scheme.Modules.pushforward i').mapIso (e.app M).symm).hom
      = (Scheme.Modules.pullback a).map (adj.unit.app M) ≫
          ((adj'.homEquiv _ _) g ≫ (Scheme.Modules.pushforward i').map k) := rfl
    _ = (adj'.homEquiv _ _)
          ((Scheme.Modules.pullback i').map ((Scheme.Modules.pullback a).map (adj.unit.app M)) ≫
            g ≫ k) :=
        (L1.trans (congrArg ((Scheme.Modules.pullback a).map (adj.unit.app M) ≫ ·) L2)).symm
    _ = (adj'.homEquiv _ _)
          (𝟙 ((Scheme.Modules.pullback i').obj ((Scheme.Modules.pullback a).obj M))) :=
        congrArg (adj'.homEquiv _ _) key
    _ = _ := L3

private theorem chartNaturality {X Y : Scheme.{u}} (f : Y ⟶ X) {P Q : X.Modules}
    [P.IsQuasicoherent] [Q.IsQuasicoherent] (φ : P ⟶ Q)
    (U : X.Opens) (V : Y.Opens) (hU : IsAffineOpen U) (hV : IsAffineOpen V)
    (hv : V ≤ f ⁻¹ᵁ U) :
    letI : Algebra Γ(X, U) Γ(Y, V) := (f.appLE U V hv).hom.toAlgebra
    ∀ t : Γ(Y, V) ⊗[Γ(X, U)] Γ(P, U),
      ((Scheme.Modules.pullback f).map φ).app V (PushforwardBaseChangeChartTensorProofs.chartTensorEquiv f P U hU V hV hv t) =
        PushforwardBaseChangeChartTensorProofs.chartTensorEquiv f Q U hU V hV hv ((sectionLinearMap φ U).baseChange Γ(Y, V) t) := by
  letI : Algebra Γ(X, U) Γ(Y, V) := (f.appLE U V hv).hom.toAlgebra
  intro t
  induction t using TensorProduct.induction_on with
  | zero => simp only [map_zero]
  | add x y hx hy => simp only [map_add, hx, hy]
  | tmul r x =>
    have hr : r ⊗ₜ[Γ(X, U)] x = r • ((1 : Γ(Y, V)) ⊗ₜ[Γ(X, U)] x) := by
      rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one]
    let eP := PushforwardBaseChangeChartTensorProofs.chartTensorEquiv f P U hU V hV hv
    let eQ := PushforwardBaseChangeChartTensorProofs.chartTensorEquiv f Q U hU V hV hv
    let k := ((Scheme.Modules.pullback f).map φ).app V
    have hP : eP (r ⊗ₜ[Γ(X, U)] x) = r • sectionUnitOn f P U V hv x :=
      (congrArg eP hr).trans ((eP.map_smul r _).trans
        (congrArg (fun t : Γ((Scheme.Modules.pullback f).obj P, V) => r • t)
          (PushforwardBaseChangeChartTensorProofs.chartTensorEquiv_one_tmul f P U hU V hV hv x)))
    let y := sectionLinearMap φ U x
    have ht : r ⊗ₜ[Γ(X, U)] y = r • ((1 : Γ(Y, V)) ⊗ₜ[Γ(X, U)] y) := by
      rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one]
    have hQ : eQ (r ⊗ₜ[Γ(X, U)] y) = r • sectionUnitOn f Q U V hv y :=
      (congrArg eQ ht).trans ((eQ.map_smul r _).trans
        (congrArg (fun t : Γ((Scheme.Modules.pullback f).obj Q, V) => r • t)
          (PushforwardBaseChangeChartTensorProofs.chartTensorEquiv_one_tmul f Q U hU V hV hv y)))
    change k (eP (r ⊗ₜ[Γ(X, U)] x)) =
      eQ ((sectionLinearMap φ U).baseChange Γ(Y, V) (r ⊗ₜ[Γ(X, U)] x))
    rw [hP, LinearMap.baseChange_tmul]
    change k (r • sectionUnitOn f P U V hv x) = eQ (r ⊗ₜ[Γ(X, U)] y)
    exact (Scheme.Modules.Hom.app_smul ((Scheme.Modules.pullback f).map φ) r _).trans
      ((congrArg (fun t : Γ((Scheme.Modules.pullback f).obj Q, V) => r • t)
        (app_sectionUnitOn_naturality f φ U V hv x)).trans hQ.symm)

set_option maxHeartbeats 400000 in
private theorem flatKernelComparison {X Y : Scheme.{u}} (f : Y ⟶ X) (hf : Flat f)
    {P Q : X.Modules} [P.IsQuasicoherent] [Q.IsQuasicoherent] (q : P ⟶ Q) :
    IsIso (kernelComparison q (Scheme.Modules.pullback f)) := by
  letI : Flat f := hf
  letI : (kernel q).IsQuasicoherent := Scheme.Modules.isQuasicoherent_kernel q
  let F := Scheme.Modules.pullback f
  let k := kernelComparison q F
  let B := {V : Y.Opens | IsAffineOpen V ∧ ∃ U : X.Opens, IsAffineOpen U ∧ V ≤ f ⁻¹ᵁ U}
  have hB : Opens.IsBasis B := by
    apply Opens.isBasis_iff_nbhd.mpr
    intro W x hx
    obtain ⟨U, hU, hxU, _⟩ := Opens.isBasis_iff_nbhd.mp X.isBasis_affineOpens
      (Opens.mem_top (f x))
    obtain ⟨V, hV, hxV, hVW⟩ := Opens.isBasis_iff_nbhd.mp Y.isBasis_affineOpens
      (show x ∈ W ⊓ f ⁻¹ᵁ U from ⟨hx, hxU⟩)
    exact ⟨V, ⟨hV, U, hU, hVW.trans inf_le_right⟩, hxV, hVW.trans inf_le_left⟩
  haveI : IsIso ((SheafOfModules.toSheaf Y.ringCatSheaf).map k) := by
    apply TopCat.Sheaf.isIso_iff_isIso_basis (B := fun V : B => V.1)
      (by simpa only [Subtype.range_coe_subtype, Set.setOf_mem_eq] using hB)
    intro V
    obtain ⟨hV, U, hU, hv⟩ := V.property
    apply (ConcreteCategory.isIso_iff_bijective _).mpr
    change Function.Bijective (k.app V.1)
    let S := Γ(Y, V.1)
    letI : Algebra Γ(X, U) S := (f.appLE U V.1 hv).hom.toAlgebra
    letI : Module.Flat Γ(X, U) S :=
      RingHom.flat_algebraMap_iff.mp (by
        rw [RingHom.algebraMap_toAlgebra]
        exact f.flat_appLE hU hV hv)
    let i := sectionLinearMap (kernel.ι q) U
    let d := sectionLinearMap q U
    have hi : Function.Injective i := kernel_ι_app_injective q U
    have hd : Function.Exact i d := by
      intro m
      constructor
      · exact exists_kernel_ι_app_eq q U m
      · rintro ⟨y, rfl⟩
        exact congrArg (fun φ => φ.app U y) (kernel.condition q)
    have hI : Function.Injective (i.baseChange S) := by
      rw [LinearMap.baseChange_eq_lTensor]
      exact Module.Flat.lTensor_preserves_injective_linearMap i hi
    have hD : Function.Exact (i.baseChange S) (d.baseChange S) := by
      rw [LinearMap.baseChange_eq_lTensor, LinearMap.baseChange_eq_lTensor]
      exact Module.Flat.lTensor_exact S hd
    let eK := PushforwardBaseChangeChartTensorProofs.chartTensorEquiv f (kernel q) U hU V.1 hV hv
    let eP := PushforwardBaseChangeChartTensorProofs.chartTensorEquiv f P U hU V.1 hV hv
    let eQ := PushforwardBaseChangeChartTensorProofs.chartTensorEquiv f Q U hU V.1 hV hv
    have hki (x) : (kernel.ι (F.map q)).app V.1 (k.app V.1 (eK x)) =
        eP (i.baseChange S x) := by
      exact (congrArg (fun φ => φ.app V.1 (eK x)) (kernelComparison_comp_ι q F)).trans
        (chartNaturality f (kernel.ι q) U V.1 hU hV hv x)
    constructor
    · intro x y he
      obtain ⟨a, rfl⟩ := eK.surjective x
      obtain ⟨b, rfl⟩ := eK.surjective y
      exact congrArg eK (hI (eP.injective ((hki a).symm.trans
        ((congrArg ((kernel.ι (F.map q)).app V.1) he).trans (hki b)))))
    · intro z
      obtain ⟨a, ha⟩ := eP.surjective ((kernel.ι (F.map q)).app V.1 z)
      have hz := congrArg (fun φ => φ.app V.1 z) (kernel.condition (F.map q))
      have hn := chartNaturality f q U V.1 hU hV hv a
      change (F.map q).app V.1 (eP a) = eQ (d.baseChange S a) at hn
      have hzero : d.baseChange S a = 0 :=
        eQ.injective (hn.symm.trans ((congrArg ((F.map q).app V.1) ha).trans
          (hz.trans (map_zero eQ).symm)))
      obtain ⟨x, hx⟩ := (hD a).mp hzero
      exact ⟨eK x, kernel_ι_app_injective (F.map q) V.1
        ((hki x).trans ((congrArg eP hx).trans ha))⟩
  haveI : IsIso ((toPresheaf Y).map k) :=
    inferInstanceAs (IsIso ((sheafToPresheaf _ _).map
      ((SheafOfModules.toSheaf Y.ringCatSheaf).map k)))
  exact isIso_of_reflects_iso k (toPresheaf Y)

set_option maxHeartbeats 400000 in
theorem closedImmersion_unit_kernel_flatBaseChange_aux {X X' Z Z' : Scheme.{u}} (j : Z ⟶ X)
    (j' : Z' ⟶ X') (c : Z' ⟶ Z) (h : X' ⟶ X) [IsClosedImmersion j] (hh : Flat h)
    (H : IsPullback j' c h j) (M : X.Modules) [M.IsQuasicoherent] :
    Nonempty ((Scheme.Modules.pullback h).obj
        (kernel ((Scheme.Modules.pullbackPushforwardAdjunction j).unit.app M)) ≅
      kernel ((Scheme.Modules.pullbackPushforwardAdjunction j').unit.app
        ((Scheme.Modules.pullback h).obj M))) := by
  let q : M ⟶ (pushforward j).obj ((Scheme.Modules.pullback j).obj M) :=
    (pullbackPushforwardAdjunction j).unit.app M
  letI : ((Scheme.Modules.pullback j).obj M).IsQuasicoherent := pullback_isQuasicoherent j M
  letI : ((pushforward j).obj ((Scheme.Modules.pullback j).obj M)).IsQuasicoherent :=
    isQuasicoherent_affinePushforward j _
  obtain ⟨e, he⟩ := restrictionComparison j j' c h H M
  let q' := (pullbackPushforwardAdjunction j').unit.app ((Scheme.Modules.pullback h).obj M)
  letI : IsIso (kernelComparison q (Scheme.Modules.pullback h)) :=
    flatKernelComparison h hh (P := M)
      (Q := (pushforward j).obj ((Scheme.Modules.pullback j).obj M)) q
  exact ⟨asIso (kernelComparison q (Scheme.Modules.pullback h)) ≪≫
    kernel.mapIso _ q' (Iso.refl _) e (by
      simpa only [Iso.refl_hom, Category.id_comp] using he)⟩

#print axioms closedImmersion_unit_kernel_flatBaseChange_aux

end HodgeLean.Foundations.Library.BaseChange.ClosedImmersionKernelFlatBaseChangeProofs
