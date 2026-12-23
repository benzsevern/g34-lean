module
-- shake: keep-all

public import HodgeLean.Foundations.Library.BaseChange.PushforwardBaseChangeChartTensorDefs

import HodgeLean.Foundations.Library.BaseChange.AffineOpenTensorEquiv
import Mathlib.Topology.Sheaves.SheafCondition.Sites

public section

noncomputable section
universe u
open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace
open scoped TensorProduct

namespace HodgeLean.Foundations.Library.BaseChange

namespace PushforwardBaseChangeChartTensorProofs

/-- The specified spectrum-chart square compares the two actual module pullbacks. -/
private def chartPullbackIso {X Y : Scheme.{u}} (p : Y ⟶ X)
    (M : X.Modules) (U : X.Opens) (hU : IsAffineOpen U)
    (V : Y.Opens) (hV : IsAffineOpen V) (h : V ≤ p ⁻¹ᵁ U) :
    (Scheme.Modules.pullback hV.fromSpec).obj ((Scheme.Modules.pullback p).obj M) ≅
      (Scheme.Modules.pullback (Spec.map (p.appLE U V h))).obj
        ((Scheme.Modules.pullback hU.fromSpec).obj M) :=
  (Scheme.Modules.pullbackComp hV.fromSpec p).app M ≪≫
    (Scheme.Modules.pullbackCongr
      ((IsAffineOpen.SpecMap_appLE_fromSpec p hU hV h).symm)).app M ≪≫
    ((Scheme.Modules.pullbackComp (Spec.map (p.appLE U V h)) hU.fromSpec).app M).symm

/-- Affine chart pullback transport retains the original section unit. -/
private theorem chartPullbackIso_unit {X Y : Scheme.{u}} (p : Y ⟶ X)
    (M : X.Modules) (U : X.Opens) (hU : IsAffineOpen U)
    (V : Y.Opens) (hV : IsAffineOpen V) (h : V ≤ p ⁻¹ᵁ U) (s : Γ(M, U)) :
    ((chartPullbackIso p M U hU V hV h).hom.app ⊤)
      (affineChartSections ((Scheme.Modules.pullback p).obj M) V hV
        (sectionUnitOn p M U V h s)) =
      ((Scheme.Modules.pullbackPushforwardAdjunction (Spec.map (p.appLE U V h))).unit.app
        ((Scheme.Modules.pullback hU.fromSpec).obj M)).app ⊤
        (affineChartSections M U hU s) := by
  have hh := sectionUnitOn_square p hV.fromSpec hU.fromSpec (Spec.map (p.appLE U V h))
    ((IsAffineOpen.SpecMap_appLE_fromSpec p hU hV h).symm) M
    U V ⊤ ⊤ h (affineChart_preimage U hU).ge
    (affineChart_preimage V hV).ge le_top s
  apply (ConcreteCategory.bijective_of_isIso
    (((Scheme.Modules.pullbackComp (Spec.map (p.appLE U V h)) hU.fromSpec).hom.app M).app ⊤)).injective
  change (((Scheme.Modules.pullbackComp (Spec.map (p.appLE U V h)) hU.fromSpec).hom.app M).app ⊤)
    (((chartPullbackIso p M U hU V hV h).hom.app ⊤) _) = _
  have hc := congrArg (fun φ :
      (Scheme.Modules.pullback hV.fromSpec).obj ((Scheme.Modules.pullback p).obj M) ⟶
        (Scheme.Modules.pullback (Spec.map (p.appLE U V h) ≫ hU.fromSpec)).obj M => φ.app ⊤
    (affineChartSections ((Scheme.Modules.pullback p).obj M) V hV
      (sectionUnitOn p M U V h s)))
    (show (chartPullbackIso p M U hU V hV h).hom ≫
        (Scheme.Modules.pullbackComp (Spec.map (p.appLE U V h)) hU.fromSpec).hom.app M =
      (Scheme.Modules.pullbackComp hV.fromSpec p).hom.app M ≫
        (Scheme.Modules.pullbackCongr
          ((IsAffineOpen.SpecMap_appLE_fromSpec p hU hV h).symm)).hom.app M from by
      simp only [chartPullbackIso, Iso.trans_hom, Iso.symm_hom,
        Iso.app_hom, Iso.app_inv, Category.assoc, Iso.inv_hom_id_app, Category.comp_id])
  refine hc.trans ?_
  have hr : ∀ t : Γ((Scheme.Modules.pullback hU.fromSpec).obj M, ⊤),
      sectionUnitOn (Spec.map (p.appLE U V h)) ((Scheme.Modules.pullback hU.fromSpec).obj M)
        ⊤ ⊤ le_top t =
      ((Scheme.Modules.pullbackPushforwardAdjunction (Spec.map (p.appLE U V h))).unit.app
        ((Scheme.Modules.pullback hU.fromSpec).obj M)).app ⊤ t := by
    intro t
    exact congrArg (fun φ => φ
      (((Scheme.Modules.pullbackPushforwardAdjunction (Spec.map (p.appLE U V h))).unit.app
        ((Scheme.Modules.pullback hU.fromSpec).obj M)).app ⊤ t))
      (((Scheme.Modules.pullback (Spec.map (p.appLE U V h))).obj
        ((Scheme.Modules.pullback hU.fromSpec).obj M)).presheaf.map_id _)
  rw [hr] at hh
  exact hh

/-- Tensor coordinates for the actual pulled-back module, using the original
spectrum-chart maps and the existing affine tensor-pullback comparison.
Source: Stacks Project, Properties of Schemes, Tag 01I6. -/
def chartTensorEquiv {X Y : Scheme.{u}} (p : Y ⟶ X)
    (M : X.Modules) [M.IsQuasicoherent] (U : X.Opens) (hU : IsAffineOpen U)
    (V : Y.Opens) (hV : IsAffineOpen V) (h : V ≤ p ⁻¹ᵁ U) :
    letI : Algebra Γ(X, U) Γ(Y, V) := (p.appLE U V h).hom.toAlgebra
    Γ(Y, V) ⊗[Γ(X, U)] Γ(M, U) ≃ₗ[Γ(Y, V)]
      Γ((Scheme.Modules.pullback p).obj M, V) := by
  letI : Algebra Γ(X, U) Γ(Y, V) := (p.appLE U V h).hom.toAlgebra
  letI := affineChartPullback_quasicoherent M U hU
  let eB := affineChartSectionsEquiv M U hU
  let eV := affineChartSectionsEquiv ((Scheme.Modules.pullback p).obj M) V hV
  let eC := ((moduleSpecΓFunctor (R := Γ(Y, V))).mapIso
    (chartPullbackIso p M U hU V hV h)).toLinearEquiv
  exact (TensorProduct.AlgebraTensorModule.congr (LinearEquiv.refl Γ(Y, V) Γ(Y, V)) eB).trans
    ((affineModuleTensorEquiv Γ(X, U) Γ(Y, V) (p.appLE U V h)
      ((Scheme.Modules.pullback hU.fromSpec).obj M)).symm.trans
        (eC.symm.trans eV.symm))

/-- The tensor coordinate comparison sends one tensor a section to its
original pullback-unit section.
Source: Stacks Project, Properties of Schemes, Tag 01I6. -/
theorem chartTensorEquiv_one_tmul {X Y : Scheme.{u}} (p : Y ⟶ X)
    (M : X.Modules) [M.IsQuasicoherent] (U : X.Opens) (hU : IsAffineOpen U)
    (V : Y.Opens) (hV : IsAffineOpen V) (h : V ≤ p ⁻¹ᵁ U) (s : Γ(M, U)) :
    letI : Algebra Γ(X, U) Γ(Y, V) := (p.appLE U V h).hom.toAlgebra
    chartTensorEquiv p M U hU V hV h (1 ⊗ₜ[Γ(X, U)] s) =
      sectionUnitOn p M U V h s := by
  letI : Algebra Γ(X, U) Γ(Y, V) := (p.appLE U V h).hom.toAlgebra
  letI := affineChartPullback_quasicoherent M U hU
  let eB := affineChartSectionsEquiv M U hU
  let eV := affineChartSectionsEquiv ((Scheme.Modules.pullback p).obj M) V hV
  let eC := ((moduleSpecΓFunctor (R := Γ(Y, V))).mapIso
    (chartPullbackIso p M U hU V hV h)).toLinearEquiv
  let eT := affineModuleTensorEquiv Γ(X, U) Γ(Y, V) (p.appLE U V h)
    ((Scheme.Modules.pullback hU.fromSpec).obj M)
  change eV.symm (eC.symm (eT.symm
    ((TensorProduct.AlgebraTensorModule.congr (LinearEquiv.refl Γ(Y, V) Γ(Y, V)) eB)
      (1 ⊗ₜ[Γ(X, U)] s)))) = _
  apply eV.symm_apply_eq.mpr
  apply eC.symm_apply_eq.mpr
  rw [TensorProduct.AlgebraTensorModule.congr_tmul]
  change (affineModuleTensorEquiv Γ(X, U) Γ(Y, V) (p.appLE U V h)
      ((Scheme.Modules.pullback hU.fromSpec).obj M)).symm
        (1 ⊗ₜ[Γ(X, U)] eB s) = _
  apply (affineModuleTensorEquiv Γ(X, U) Γ(Y, V) (p.appLE U V h)
    ((Scheme.Modules.pullback hU.fromSpec).obj M)).injective
  rw [LinearEquiv.apply_symm_apply]
  have hu := chartPullbackIso_unit p M U hU V hV h s
  change eC (eV
    (sectionUnitOn p M U V h s)) = _ at hu
  rw [hu]
  exact (affineModuleTensorEquiv_unit Γ(X, U) Γ(Y, V) (p.appLE U V h)
    ((Scheme.Modules.pullback hU.fromSpec).obj M) (eB s)).symm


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

/-- The adjunction comparison carries the restricted unit for the base map to
the restricted unit for the other side of the square.
Source: Stacks Project, Cohomology, Remark 20.28.3 (Tag 08HY). -/
theorem comparison_sectionUnitOn
    {X Y X' Y' : Scheme.{0}}
    (p : X ⟶ Y) (p' : X' ⟶ Y') (a : X' ⟶ X) (b : Y' ⟶ Y)
    (w : p' ≫ b = a ≫ p) (N : X.Modules)
    (U : Y.Opens) (V : Y'.Opens) (h : V ≤ b ⁻¹ᵁ U)
    (s : Γ((Scheme.Modules.pushforward p).obj N, U)) :
    (Scheme.Modules.pushforwardBaseChangeMap p p' a b w N).app V
      (sectionUnitOn b ((Scheme.Modules.pushforward p).obj N) U V h s) =
      sectionUnitOn a N (p ⁻¹ᵁ U) (p' ⁻¹ᵁ V)
        (pushforwardBaseChange_preimage_le p p' a b w U V h) s := by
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
  let k := pushforwardBaseChange_preimage_le p p' a b w U V h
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
  have hf : (Scheme.Modules.pushforwardBaseChangeMap p p' a b w N).app V z =
      t.app W (sectionUnitOn p' B V W le_rfl z) := by
    change (adj'.homEquiv B D t).app V z = _
    rw [Adjunction.homEquiv_unit, sectionUnitOn_full]
    rfl
  change (Scheme.Modules.pushforwardBaseChangeMap p p' a b w N).app V z =
    sectionUnitOn a N P W k s
  rw [hf]
  change ((Scheme.Modules.pullback a).map c).app W
      (e.hom.app W (sectionUnitOn p' B V W le_rfl z)) =
    sectionUnitOn a N P W k s
  rw [hh]
  have hn := app_sectionUnitOn_naturality a c P W k (sectionUnitOn p E U P le_rfl s)
  exact hn.trans (congrArg (sectionUnitOn a N P W k) hc)

end PushforwardBaseChangeChartTensorProofs

set_option maxRecDepth 1024 in
theorem pushforwardBaseChangeMap_affineChartTensor_aux
    {X Y X' Y' : Scheme.{0}}
    (p : X ⟶ Y) (p' : X' ⟶ Y') (a : X' ⟶ X) (b : Y' ⟶ Y)
    (w : p' ≫ b = a ≫ p) (N : X.Modules)
    (hqc : ((Scheme.Modules.pushforward p).obj N).IsQuasicoherent)
    (U : Y.affineOpens) (V : Y'.affineOpens) (h : V.1 ≤ b ⁻¹ᵁ U.1) :
    letI : Algebra Γ(Y, U.1) Γ(Y', V.1) := (b.appLE U.1 V.1 h).hom.toAlgebra
    ∃ e : Γ(Y', V.1) ⊗[Γ(Y, U.1)] Γ((Scheme.Modules.pushforward p).obj N, U.1) ≃ₗ[Γ(Y', V.1)]
        Γ((Scheme.Modules.pullback b).obj ((Scheme.Modules.pushforward p).obj N), V.1),
      (∀ s : Γ((Scheme.Modules.pushforward p).obj N, U.1),
        e (1 ⊗ₜ[Γ(Y, U.1)] s) = sectionUnitOn b ((Scheme.Modules.pushforward p).obj N) U.1 V.1 h s) ∧
      IsPushforwardBaseChangeChartTensor p p' a b w N U.1 V.1 h
        (((Scheme.Modules.pushforwardBaseChangeMap p p' a b w N).val.app (Opposite.op V.1)).hom.comp e.toLinearMap) := by
  letI : ((Scheme.Modules.pushforward p).obj N).IsQuasicoherent := hqc
  let E := (Scheme.Modules.pushforward p).obj N
  letI : Algebra Γ(Y, U.1) Γ(Y', V.1) := (b.appLE U.1 V.1 h).hom.toAlgebra
  let e := PushforwardBaseChangeChartTensorProofs.chartTensorEquiv b E U.1 U.2 V.1 V.2 h
  have he := PushforwardBaseChangeChartTensorProofs.chartTensorEquiv_one_tmul b E U.1 U.2 V.1 V.2 h
  refine ⟨e, he, ?_⟩
  intro r s
  let f := (Scheme.Modules.pushforwardBaseChangeMap p p' a b w N).val.app (op V.1)
  let t := f.hom.comp e.toLinearMap
  change t (r ⊗ₜ[Γ(Y, U.1)] s) = _
  have hr : r ⊗ₜ[Γ(Y, U.1)] s = r • (1 ⊗ₜ[Γ(Y, U.1)] s) := by
    rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one]
  rw [hr, t.map_smul]
  change r • f (e (1 ⊗ₜ[Γ(Y, U.1)] s)) = _
  rw [he]
  exact congrArg (fun x => r • x)
    (PushforwardBaseChangeChartTensorProofs.comparison_sectionUnitOn p p' a b w N U.1 V.1 h s)

theorem pushforwardBaseChangeMap_isIso_of_affineChartTensor_aux
    {X Y X' Y' : Scheme.{0}}
    (p : X ⟶ Y) (p' : X' ⟶ Y') (a : X' ⟶ X) (b : Y' ⟶ Y)
    (w : p' ≫ b = a ≫ p) (N : X.Modules)
    (hcharts : ∀ (U : Y.affineOpens) (V : Y'.affineOpens) (h : V.1 ≤ b ⁻¹ᵁ U.1),
      letI : Algebra Γ(Y, U.1) Γ(Y', V.1) := (b.appLE U.1 V.1 h).hom.toAlgebra
      ∃ e : Γ(Y', V.1) ⊗[Γ(Y, U.1)] Γ((Scheme.Modules.pushforward p).obj N, U.1) ≃ₗ[Γ(Y', V.1)]
          Γ((Scheme.Modules.pullback b).obj ((Scheme.Modules.pushforward p).obj N), V.1),
        IsPushforwardBaseChangeChartTensor p p' a b w N U.1 V.1 h
          (((Scheme.Modules.pushforwardBaseChangeMap p p' a b w N).val.app (Opposite.op V.1)).hom.comp e.toLinearMap))
    (hTensor : ∀ (U : Y.affineOpens) (V : Y'.affineOpens) (h : V.1 ≤ b ⁻¹ᵁ U.1),
      letI : Algebra Γ(Y, U.1) Γ(Y', V.1) := (b.appLE U.1 V.1 h).hom.toAlgebra
      ∃ t : Γ(Y', V.1) ⊗[Γ(Y, U.1)] Γ((Scheme.Modules.pushforward p).obj N, U.1) →ₗ[Γ(Y', V.1)]
        Γ((Scheme.Modules.pushforward p').obj ((Scheme.Modules.pullback a).obj N), V.1),
        IsPushforwardBaseChangeChartTensor p p' a b w N U.1 V.1 h t ∧ Function.Bijective t) :
    IsIso (Scheme.Modules.pushforwardBaseChangeMap p p' a b w N) := by
  let B := {V : Y'.affineOpens // ∃ U : Y.affineOpens, V.1 ≤ b ⁻¹ᵁ U.1}
  have hB : Opens.IsBasis (Set.range (fun V : B => V.1.1)) := by
    rw [Opens.isBasis_iff_nbhd]
    intro W x hx
    obtain ⟨U, hU, hxU, _⟩ := (Opens.isBasis_iff_nbhd.mp Y.isBasis_affineOpens)
      (Opens.mem_top (b x))
    obtain ⟨V, hV, hxV, hVW⟩ := (Opens.isBasis_iff_nbhd.mp Y'.isBasis_affineOpens)
      (show x ∈ W ⊓ b ⁻¹ᵁ U from ⟨hx, hxU⟩)
    exact ⟨V, ⟨⟨⟨V, hV⟩, ⟨U, hU⟩, hVW.trans inf_le_right⟩, rfl⟩,
      hxV, hVW.trans inf_le_left⟩
  let f := Scheme.Modules.pushforwardBaseChangeMap p p' a b w N
  haveI : IsIso ((SheafOfModules.toSheaf Y'.ringCatSheaf).map f) := by
    apply TopCat.Sheaf.isIso_iff_isIso_basis (B := fun V : B => V.1.1) hB
    intro V
    obtain ⟨U, h⟩ := V.2
    letI : Algebra Γ(Y, U.1) Γ(Y', V.1.1) := (b.appLE U.1 V.1.1 h).hom.toAlgebra
    obtain ⟨e, he⟩ := hcharts U V.1 h
    obtain ⟨t, ht, hb⟩ := hTensor U V.1 h
    let g := (f.val.app (op V.1.1)).hom.comp e.toLinearMap
    have hEq : g = t := by
      apply LinearMap.ext
      intro z
      induction z using TensorProduct.induction_on with
      | zero => exact g.map_zero.trans t.map_zero.symm
      | tmul r s => exact (he r s).trans (ht r s).symm
      | add x y hx hy =>
        exact (g.map_add x y).trans ((congrArg₂ (· + ·) hx hy).trans (t.map_add x y).symm)
    have hb' : Function.Bijective g := by
      rw [hEq]
      exact hb
    apply (ConcreteCategory.isIso_iff_bijective _).mpr
    exact (e.bijective.of_comp_iff _).mp hb'
  haveI : IsIso ((Scheme.Modules.toPresheaf Y').map f) :=
    inferInstanceAs (IsIso ((sheafToPresheaf _ _).map
      ((SheafOfModules.toSheaf Y'.ringCatSheaf).map f)))
  exact isIso_of_reflects_iso f (Scheme.Modules.toPresheaf Y')

end HodgeLean.Foundations.Library.BaseChange
