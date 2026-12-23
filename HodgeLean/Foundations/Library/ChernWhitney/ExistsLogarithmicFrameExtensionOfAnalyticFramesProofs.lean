module

public import HodgeLean.Foundations.Library.ChernWhitney.LineChernExponentialStepsDefs
import HodgeLean.Foundations.LefschetzOneOne.StageTwo.OpenFrameLiftChange
import HodgeLean.Foundations.LefschetzOneOne.StageTwo.OpenFrameLiftRestriction
import HodgeLean.Foundations.LefschetzOneOne.StageTwo.FrameComponents
import HodgeLean.Foundations.Library.Families.RingedPullbackFrame
import Mathlib.Algebra.Homology.ShortComplex.Pushout

/-! # Local lifts in the pushout of an analytic frame extension -/

public noncomputable section

open AlgebraicGeometry AlgebraicGeometry.ComplexPoint AlgebraicTopology.Singular CategoryTheory
open CategoryTheory.Limits TopologicalSpace
open HodgeLean.Foundations.BundleResolution HodgeLean.Foundations.BundleThom
open HodgeLean.Foundations.Curves.Picard.LineBundles HodgeLean.Foundations.Library.Families
open HodgeLean.Foundations.LefschetzOneOne HodgeLean.Foundations.LefschetzOneOne.StageTwo

namespace HodgeLean.Foundations.Library.ChernWhitney.ExistsLogarithmicFrameExtensionOfAnalyticFramesProofs

theorem frameExtensionPushout
    (Y : Over (Spec ↧ℂ)) [IsIntegral Y.left] [Smooth Y.hom] [IsProjective Y.hom]
    (E : I1ComplexBundle (ComplexPoint Y) 1) (D : LineBundleFrameCharts E)
    (A : AnalyticLine Y) (F : FrameExtension A)
    (e : ∀ i, StageTwo.Frame A (D.opens i))
    (he : ∀ i k, D.transition i k = holomorphicUnitContinuous Y (D.opens i ⊓ D.opens k)
      (transitionUnit (restrictFrame (homOfLE inf_le_left) (e i))
        (restrictFrame (homOfLE inf_le_right) (e k)) (D.opens i ⊓ D.opens k) le_rfl)) :
    ∃ Q : LineLogarithmicExtension D,
      Q.cohomologyClass = Sheaf.H.map.{0} (unitRationalQuotient Y) 1 F.picardClass := by
  let S := ShortComplex.mk F.inclusion F.projection F.zero
  let u := unitRationalQuotient Y
  let P := S.push u
  have hP : P.ShortExact := F.exact.push u
  let m : F.middle ⟶ P.X₂ := pushout.inl S.f u
  have hin : S.f ≫ m = u ≫ P.f := pushout.condition
  have hproj : m ≫ P.g = S.g := pushout.inl_desc _ _ _
  let Q : LineLogarithmicExtension D := {
    middle := P.X₂
    inclusion := P.f
    projection := P.g
    zero := P.zero
    exact := hP
    lift := fun i => m.hom.app _ (SplitFrame.openFrameLift F (e i))
    lift_one := by
      intro i
      have h := congrArg (fun a => a.hom.app (Opposite.op (D.opens i))
        (SplitFrame.openFrameLift F (e i))) hproj
      exact h.trans (SplitFrame.openFrameLift_projection F (e i))
    overlap := by
      intro i k
      let W := D.opens i ⊓ D.opens k
      let ei := restrictFrame (homOfLE (inf_le_left : W ≤ D.opens i)) (e i)
      let ek := restrictFrame (homOfLE (inf_le_right : W ≤ D.opens k)) (e k)
      let a := SplitFrame.openFrameChangeSection ei ek W le_rfl
      refine ⟨u.hom.app (Opposite.op W) a, ?_, ?_⟩
      · rw [← NatTrans.naturality_apply m.hom, ← NatTrans.naturality_apply m.hom,
          ← map_sub, SplitFrame.openFrameLift_restrict, SplitFrame.openFrameLift_restrict]
        have h := sub_eq_iff_eq_add.mpr (SplitFrame.openFrameLift_change F ei ek)
        rw [h]
        exact congrArg (fun b => b.hom.app (Opposite.op W) a) hin
      · rw [he i k]
        let T := TopCat.of (ComplexPoint Y)
        let c := logarithmicRawOneCycle T W (holomorphicUnitContinuous Y W a.toMul)
        have h := congrArg (fun b => b c) (rawCycleQuotientSectionMap_one Y W)
        change (singularQuotientToOne T).hom.app (Opposite.op W)
            (rawCycleQuotientSectionMap Y W c) =
          (openRawToSingularCochainSheafComplex ℚ T W).f 1
            ((openRawSingularCochainComplex ℚ T W).iCycles 1 c) at h
        have hq : rawCycleQuotientSectionMap Y W c = u.hom.app (Opposite.op W) a :=
          logarithmicRawOneCycle_quotientSection Y W a
        have hc : (openRawSingularCochainComplex ℚ T W).iCycles 1 c =
            logarithmicRawOneCochain T W (holomorphicUnitContinuous Y W a.toMul) :=
          logarithmicRawOneCycle_ι T W _
        rw [hq, hc] at h
        exact h }
  refine ⟨Q, ?_⟩
  let φ : S ⟶ P := {
    τ₁ := u
    τ₂ := m
    τ₃ := 𝟙 _
    comm₁₂ := hin.symm
    comm₂₃ := hproj.trans (Category.comp_id _).symm }
  have h := ShortComplex.ShortExact.extClass_naturality.{0} F.exact hP φ
  change F.picardClass.comp (Abelian.Ext.mk₀ u) (add_zero 1) =
    (Abelian.Ext.mk₀ (𝟙 _)).comp Q.cohomologyClass (zero_add 1) at h
  rw [Abelian.Ext.mk₀_id_comp] at h
  exact h.symm

theorem evaluatedTransitionCoefficient
    {Z Y : Over (Spec ↧ℂ)} [IsIntegral Y.left] [Smooth Y.hom] [IsProjective Y.hom]
    (L : Line Z.left) (f : Y ⟶ Z) :
    let c := L.frameCover.cocycle
    let A := AnalyticPullback.analytifiedLine Y (L.pullback f.left)
    let V := fun i : c.I => (Opens.map (analyticToZariski Y)).obj (f.left ⁻¹ᵁ c.opens i)
    ∃ e : ∀ i, StageTwo.Frame A (V i),
      ∀ i k (y : ↑(V i ⊓ V k)),
        (holomorphicUnitContinuous Y (V i ⊓ V k)
          (transitionUnit (restrictFrame (homOfLE inf_le_left) (e i))
            (restrictFrame (homOfLE inf_le_right) (e k)) (V i ⊓ V k) le_rfl) y).1 =
        Point.evaluate (f.left ⁻¹ᵁ (c.opens i ⊓ c.opens k))
          (f.left.app _ (c.value i k _ inf_le_left inf_le_right :
            Γ(Z.left, c.opens i ⊓ c.opens k))) y.1 := by
  let c := L.frameCover.cocycle
  let A := AnalyticPullback.analytifiedLine Y (L.pullback f.left)
  let p := f.left
  let a := analyticToZariski Y
  let φ := p.toRingCatSheafHom
  let ψ : Y.left.ringCatSheaf ⟶ ((Opens.map a).sheafPushforwardContinuous RingCat
      (Opens.grothendieckTopology Y.left) (Opens.grothendieckTopology (TopCat.of (ComplexPoint Y)))).obj
      (analyticRing Y) := analytificationRingMap Y
  letI : (SheafOfModules.pushforward.{0} (F := Opens.map a) ψ).IsRightAdjoint :=
    RingedPullbackFrameProofs.pushforwardIsRightAdjoint a ψ
  let M := L.module
  let N := (Scheme.Modules.pullback p).obj M
  let V := fun i : c.I => (Opens.map a).obj (p ⁻¹ᵁ c.opens i)
  let E (i : c.I) : M.over (c.opens i) ≅
      SheafOfModules.unit (Z.left.ringCatSheaf.over (c.opens i)) :=
    frameOver (L.trivial i).choose_spec.2.some
  let F (i : c.I) : N.over (p ⁻¹ᵁ c.opens i) ≅
      SheafOfModules.unit (Y.left.ringCatSheaf.over (p ⁻¹ᵁ c.opens i)) :=
    AnalyticPullback.pullbackFrame p.base φ (c.opens i) (E i)
  let e (i : c.I) : StageTwo.Frame A (V i) :=
    AnalyticPullback.pullbackFrame a ψ (p ⁻¹ᵁ c.opens i) (F i)
  refine ⟨e, ?_⟩
  intro i k y
  let W := c.opens i ⊓ c.opens k
  let W' := p ⁻¹ᵁ W
  let U := (Opens.map a).obj W'
  have hiU : U ≤ V i := (Opens.map a).monotone ((Opens.map p.base).monotone inf_le_left)
  have hkU : U ≤ V k := (Opens.map a).monotone ((Opens.map p.base).monotone inf_le_right)
  let s : M.val.obj (Opposite.op W) :=
    (localSheafFrameCoordinate (E i) W inf_le_left).symm (1 : Γ(Z.left, W))
  let t : N.val.obj (Opposite.op W') :=
    ((SheafOfModules.pullbackPushforwardAdjunction.{0} φ).unit.app M).val.app
      (Opposite.op W) s
  let r : A.module.val.obj (Opposite.op U) :=
    ((SheafOfModules.pullbackPushforwardAdjunction.{0} ψ).unit.app N).val.app
      (Opposite.op W') t
  have hcoord (l : c.I) (hl : W ≤ c.opens l) :
      frameComponent (e l) U ((Opens.map a).monotone ((Opens.map p.base).monotone hl)) r =
        ψ.hom.app (Opposite.op W')
          (φ.hom.app (Opposite.op W) (localSheafFrameCoordinate (E l) W hl s)) := by
    change localSheafFrameCoordinate (e l) U _ r = _
    calc
      _ = ψ.hom.app (Opposite.op W')
          (localSheafFrameCoordinate (F l) W' ((Opens.map p.base).monotone hl) t) :=
        RingedPullbackFrame.localSheafFrameCoordinate_pullbackFrame a ψ (F l) W'
          ((Opens.map p.base).monotone hl) t
      _ = _ := congrArg (ψ.hom.app (Opposite.op W') ·)
        (RingedPullbackFrame.localSheafFrameCoordinate_pullbackFrame p.base φ (E l) W hl s)
  have hi : frameComponent (e i) U hiU r = 1 := by
    calc
      _ = ψ.hom.app (Opposite.op W')
          (φ.hom.app (Opposite.op W) (localSheafFrameCoordinate (E i) W inf_le_left s)) :=
        hcoord i inf_le_left
      _ = 1 := by
        have hs : localSheafFrameCoordinate (E i) W inf_le_left s = (1 : Γ(Z.left, W)) :=
          (localSheafFrameCoordinate (E i) W inf_le_left).apply_symm_apply _
        rw [hs]
        exact (congrArg (ψ.hom.app (Opposite.op W') ·)
          (φ.hom.app (Opposite.op W)).hom.map_one).trans
            (ψ.hom.app (Opposite.op W')).hom.map_one
  have hk : frameComponent (e k) U hkU r =
      ψ.hom.app (Opposite.op W')
        (f.left.app W (c.value i k W inf_le_left inf_le_right : Γ(Z.left, W))) :=
    hcoord k inf_le_right
  have hchange : frameComponent (e k) U hkU r =
      transitionCoefficient (restrictFrame (homOfLE hiU) (e i))
        (restrictFrame (homOfLE hkU) (e k)) U le_rfl := by
    have h := frameComponent_change (restrictFrame (homOfLE hiU) (e i))
      (restrictFrame (homOfLE hkU) (e k)) U le_rfl r
    rw [frameComponent_restrictFrame, frameComponent_restrictFrame, hi, mul_one] at h
    exact h
  exact congrArg (fun b : (analyticRing Y).obj.obj (Opposite.op U) => b.val y)
    (hchange.symm.trans hk)

#print axioms frameExtensionPushout
#print axioms evaluatedTransitionCoefficient

end HodgeLean.Foundations.Library.ChernWhitney.ExistsLogarithmicFrameExtensionOfAnalyticFramesProofs
