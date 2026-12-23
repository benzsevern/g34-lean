module

public import HodgeLean.Foundations.Library.BaseChange.AffineChartSections
public import HodgeLean.Foundations.Library.BaseChange.AffineTensorSectionMap
public import HodgeLean.Foundations.Library.BaseChange.SectionUnitSquare

@[expose] public section

/-! # Module tensor coordinates on an affine source and target chart -/
noncomputable section
universe u
set_option maxHeartbeats 200000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open CategoryTheory AlgebraicGeometry Opposite
open scoped TensorProduct
namespace HodgeLean.Foundations.Library.BaseChange

/-- The affine spectrum charts commute with the original section-ring map. -/
theorem affineChart_square {X Y : Scheme.{u}} (p : Y ⟶ X)
    (U : X.Opens) (hU : IsAffineOpen U) (hV : IsAffineOpen (p ⁻¹ᵁ U)) :
    hV.fromSpec ≫ p = Spec.map (p.app U) ≫ hU.fromSpec := by
  simpa only [Scheme.Hom.appLE_eq_app] using
    (IsAffineOpen.SpecMap_appLE_fromSpec p hU hV le_rfl).symm

/-- The specified spectrum-chart square compares the two actual module pullbacks. -/
def affineChartPullbackIso {X Y : Scheme.{u}} (p : Y ⟶ X)
    (M : X.Modules) (U : X.Opens) (hU : IsAffineOpen U)
    (hV : IsAffineOpen (p ⁻¹ᵁ U)) :
    (Scheme.Modules.pullback hV.fromSpec).obj ((Scheme.Modules.pullback p).obj M) ≅
      (Scheme.Modules.pullback (Spec.map (p.app U))).obj
        ((Scheme.Modules.pullback hU.fromSpec).obj M) :=
  (Scheme.Modules.pullbackComp hV.fromSpec p).app M ≪≫
    (Scheme.Modules.pullbackCongr
      (affineChart_square p U hU hV)).app M ≪≫
    ((Scheme.Modules.pullbackComp (Spec.map (p.app U)) hU.fromSpec).app M).symm

/-- Affine chart pullback transport retains the original section unit. -/
theorem affineChartPullbackIso_unit {X Y : Scheme.{u}} (p : Y ⟶ X)
    (M : X.Modules) (U : X.Opens) (hU : IsAffineOpen U)
    (hV : IsAffineOpen (p ⁻¹ᵁ U)) (s : Γ(M, U)) :
    ((affineChartPullbackIso p M U hU hV).hom.app ⊤)
      (affineChartSections ((Scheme.Modules.pullback p).obj M) (p ⁻¹ᵁ U) hV
        (((Scheme.Modules.pullbackPushforwardAdjunction p).unit.app M).app U s)) =
      ((Scheme.Modules.pullbackPushforwardAdjunction (Spec.map (p.app U))).unit.app
        ((Scheme.Modules.pullback hU.fromSpec).obj M)).app ⊤
        (affineChartSections M U hU s) := by
  have hh := sectionUnitOn_square p hV.fromSpec hU.fromSpec (Spec.map (p.app U))
    (affineChart_square p U hU hV) M
    U (p ⁻¹ᵁ U) ⊤ ⊤ le_rfl (affineChart_preimage U hU).ge
    (affineChart_preimage (p ⁻¹ᵁ U) hV).ge le_top s
  apply (ConcreteCategory.bijective_of_isIso
    (((Scheme.Modules.pullbackComp (Spec.map (p.app U)) hU.fromSpec).hom.app M).app ⊤)).injective
  change (((Scheme.Modules.pullbackComp (Spec.map (p.app U)) hU.fromSpec).hom.app M).app ⊤)
    (((affineChartPullbackIso p M U hU hV).hom.app ⊤) _) = _
  have hc := congrArg (fun φ :
      (Scheme.Modules.pullback hV.fromSpec).obj ((Scheme.Modules.pullback p).obj M) ⟶
        (Scheme.Modules.pullback (Spec.map (p.app U) ≫ hU.fromSpec)).obj M => φ.app ⊤
    (affineChartSections ((Scheme.Modules.pullback p).obj M) (p ⁻¹ᵁ U) hV
      (((Scheme.Modules.pullbackPushforwardAdjunction p).unit.app M).app U s)))
    (show (affineChartPullbackIso p M U hU hV).hom ≫
        (Scheme.Modules.pullbackComp (Spec.map (p.app U)) hU.fromSpec).hom.app M =
      (Scheme.Modules.pullbackComp hV.fromSpec p).hom.app M ≫
        (Scheme.Modules.pullbackCongr
          (affineChart_square p U hU hV)).hom.app M from by
      simp only [affineChartPullbackIso, Iso.trans_hom, Iso.symm_hom,
        Iso.app_hom, Iso.app_inv, Category.assoc, Iso.inv_hom_id_app, Category.comp_id])
  refine hc.trans ?_
  have hp : sectionUnitOn p M U (p ⁻¹ᵁ U) le_rfl s =
      ((Scheme.Modules.pullbackPushforwardAdjunction p).unit.app M).app U s := by
    exact congrArg (fun φ => φ
      (((Scheme.Modules.pullbackPushforwardAdjunction p).unit.app M).app U s))
      (((Scheme.Modules.pullback p).obj M).presheaf.map_id _)
  rw [hp] at hh
  have hr : ∀ t : Γ((Scheme.Modules.pullback hU.fromSpec).obj M, ⊤),
      sectionUnitOn (Spec.map (p.app U)) ((Scheme.Modules.pullback hU.fromSpec).obj M)
        ⊤ ⊤ le_top t =
      ((Scheme.Modules.pullbackPushforwardAdjunction (Spec.map (p.app U))).unit.app
        ((Scheme.Modules.pullback hU.fromSpec).obj M)).app ⊤ t := by
    intro t
    exact congrArg (fun φ => φ
      (((Scheme.Modules.pullbackPushforwardAdjunction (Spec.map (p.app U))).unit.app
        ((Scheme.Modules.pullback hU.fromSpec).obj M)).app ⊤ t))
      (((Scheme.Modules.pullback (Spec.map (p.app U))).obj
        ((Scheme.Modules.pullback hU.fromSpec).obj M)).presheaf.map_id _)
  rw [hr] at hh
  exact hh


#print axioms affineChartPullbackIso
#print axioms affineChartPullbackIso_unit
end HodgeLean.Foundations.Library.BaseChange
