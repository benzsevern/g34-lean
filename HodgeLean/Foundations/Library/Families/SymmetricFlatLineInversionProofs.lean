module

public import HodgeLean.Foundations.Library.Families.SymmetricFlatLineInversionDefs
public import HodgeLean.Foundations.Library.Families.ComplexRosatiPullbackRatio
import HodgeLean.Foundations.Library.Families.ComplexRosatiCocycleTools
import HodgeLean.Foundations.Library.Families.FLTMarkedRepProofs
import HodgeLean.Foundations.Library.Families.ModulesPullbackTriv
import HodgeLean.Foundations.Library.Families.RingedPullbackFrame
import HodgeLean.Foundations.Program.TorusAlgebraizationB51Sections
import Mathlib.Analysis.Complex.Liouville

/-! # Proofs for inversion in marked flat coordinates -/

public section

open HodgeLean.Foundations.Library.Families.ComplexRosatiPullbackRatio
open HodgeLean.Foundations.Library.Families.ComplexRosatiCocycleFrames
open HodgeLean.Foundations.Library.Families.FLTMarkedRepProofs (markedUniformization_cover_add)
open HodgeLean.Foundations.Library.Families.RelativeSymmetricLineTorsion (fixedLineAction)
open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace Filter Topology
open HodgeLean.Foundations.Curves.Picard.LineBundles
open HodgeLean.Foundations.LefschetzOneOne
open HodgeLean.Foundations.Program
open HodgeLean.Foundations.Library.Families.ThetaAmpleComparison
open scoped CategoryTheory.MonObj

namespace HodgeLean.Foundations.Library.Families.SymmetricFlatLine

private theorem cover_inversion
    (X : Over (Spec ↧ℂ)) [GrpObj X] [IsCommMonObj X] [IsIntegral X.left]
    [Smooth X.hom] [IsProjective X.hom]
    (z : b5_V (Fin (markedUniformization X).rank → ℤ) (markedUniformization X).filtration) :
    Point.map ι[X] ((markedUniformization X).cover z) = (markedUniformization X).cover (-z) := by
  let u := markedUniformization X
  have hzero : u.cover 0 = 1 := by
    have h := markedUniformization_cover_add X 0 0
    rw [zero_add] at h
    exact (mul_left_cancel ((mul_one (u.cover 0)).trans h)).symm
  change u.cover z ≫ (𝟙 X)⁻¹ = u.cover (-z)
  rw [GrpObj.comp_inv, Category.comp_id]
  apply (inv_eq_of_mul_eq_one_right ?_)
  rw [← markedUniformization_cover_add, add_neg_cancel]
  exact hzero

section Sections

variable {X : Over (Spec ↧ℂ)} [IsIntegral X.left] [Smooth X.hom] [IsProjective X.hom]
  {u : MarkedUniformization X}
  {M N : X.left.Modules}
  {e : (Fin u.rank → ℤ) → b5_V (Fin u.rank → ℤ) u.filtration → ℂ}

private noncomputable def transportCoordinates (i : N ≅ M)
    (h : HasCocycleCoordinates X M u e) : HasCocycleCoordinates X N u e := by
  let j := (analytifyModules X).mapIso i
  let s := fun U : Opens (ComplexPoint X) ↦
    ((PresheafOfModules.evaluation (analyticRing X).obj (op U)).mapIso
      ((SheafOfModules.forget _).mapIso j)).toLinearEquiv
  refine ⟨fun U ↦ (s U).toAddEquiv.trans (h.sections U), ?_, ?_⟩
  · intro U V hVU m z
    change (h.sections V (j.hom.val.app (op V)
      (((analytifyModules X).obj N).val.map (homOfLE hVU).op m))).val z =
      (h.sections U (j.hom.val.app (op U) m)).val ⟨z.val, hVU z.2⟩
    rw [PresheafOfModules.naturality_apply j.hom.val]
    exact h.restrict hVU _ z
  · intro U g m z
    change (h.sections U (j.hom.val.app (op U) (g • m))).val z = _
    rw [(j.hom.val.app (op U)).hom.map_smul]
    exact h.smul U g _ z

private theorem anUnit_map (i : N ⟶ M) (W : X.left.Opens) (s : Γ(N, W)) :
    ((analytifyModules X).map i).val.app (op (anOpen W)) (anUnit N W s) =
      anUnit M W (i.app W s) := by
  letI : (SheafOfModules.pushforward.{0} (F := Opens.map (analyticToZariski X))
      (anRingMap (X := X))).IsRightAdjoint :=
    RingedPullbackFrameProofs.pushforwardIsRightAdjoint (analyticToZariski X) (anRingMap (X := X))
  have h := (SheafOfModules.pullbackPushforwardAdjunction.{0}
    (anRingMap (X := X))).unit.naturality i
  exact congrArg (fun f ↦ f.val.app (op W) s) h.symm

private theorem sections_inversion_comparison
    (φ : X ⟶ X) (hφ : ∀ z, Point.map φ (u.cover z) = u.cover (-z))
    (hM : Scheme.Modules.IsInvertible M)
    (i : (Scheme.Modules.pullback φ.left).obj M ≅ M)
    (hdiff : ∀ l, Differentiable ℂ (e l)) (hne : ∀ l z, e l z ≠ 0)
    (h : HasCocycleCoordinates X M u e) :
    ∃ a : b5_V (Fin u.rank → ℤ) u.filtration → ℂ,
      Differentiable ℂ a ∧ (∀ z, a z ≠ 0) ∧
      (∀ l z, a (z + b5_lattice _ u.filtration l) * e (-l) (-z) = e l z * a z) ∧
      ∀ (W : X.left.Opens) (s : Γ(M, W)) (z : b5_V _ u.filtration)
        (hz : z ∈ u.domain 0 (anOpen (φ.left ⁻¹ᵁ W)))
        (hneg : -z ∈ u.domain 0 (anOpen W)),
        (h.sections (anOpen (φ.left ⁻¹ᵁ W))
          (anUnit M _ (i.hom.app _ (pbUnit φ M W s)))).val ⟨z, hz⟩ =
          a z * (h.sections (anOpen W) (anUnit M W s)).val ⟨-z, hneg⟩ := by
  classical
  let h' := transportCoordinates i h
  have hlift : ∀ z, Point.map φ (u.cover z) =
      u.cover ((-LinearMap.id : b5_V _ u.filtration →ₗ[ℂ] _) z + 0) := by
    simpa only [LinearMap.neg_apply, LinearMap.id_apply, add_zero] using hφ
  have hpre (W : X.left.Opens) (z : b5_V _ u.filtration) :
      z ∈ u.domain 0 (anOpen (φ.left ⁻¹ᵁ W)) ↔ -z ∈ u.domain 0 (anOpen W) := by
    simpa only [LinearMap.neg_apply, LinearMap.id_apply, add_zero] using
      mem_domain_preimage u φ (-LinearMap.id) 0 hlift W z
  choose U hU E using exists_algFrame hM
  let x := fun z ↦ (u.cover (-z)).underlying
  have hu (z : b5_V _ u.filtration) : -z ∈ u.domain 0 (anOpen (U (x z))) :=
    ComplexRosatiCocycleUnit.domain_mem_of_cover u (hU (x z))
  let a : b5_V _ u.filtration → ℂ := fun z ↦
    bval φ h' (E (x z)).some z ((hpre _ _).2 (hu z)) / aval h (E (x z)).some (-z) (hu z)
  have ha {W : X.left.Opens} (F : AlgFrame M W) (z : b5_V _ u.filtration)
      (hw : -z ∈ u.domain 0 (anOpen W)) :
      a z = bval φ h' F z ((hpre _ _).2 hw) / aval h F (-z) hw := by
    have hratio :=
      ratio_eq hM hdiff hne h h' hlift (E (x z)).some F z
        (by simpa only [LinearMap.neg_apply, LinearMap.id_apply, add_zero] using hu z)
        (by simpa only [LinearMap.neg_apply, LinearMap.id_apply, add_zero] using hw)
    simpa only [a, inv_div, LinearMap.neg_apply, LinearMap.id_apply, add_zero] using
      congrArg (fun t : ℂ ↦ t⁻¹) hratio
  refine ⟨a, ?_, ?_, ?_, ?_⟩
  · intro z
    let W := U (x z)
    let F := (E (x z)).some
    have hz := (hpre W z).2 (hu z)
    obtain ⟨Ga, hGa, hva⟩ :=
      (h.sections (anOpen W) (frameSection (anFrame F) _ le_rfl)).2.1
    obtain ⟨Gb, hGb, hvb⟩ := (h'.sections (anOpen (φ.left ⁻¹ᵁ W))
      (frameSection (anFrame (pbFrame φ F)) _ le_rfl)).2.1
    have hGa0 : Ga (-z) ≠ 0 := by
      rw [← hva ⟨-z, hu z⟩]
      exact frame_coordinate_ne_zero hM hdiff hne h _ _
    have hn : DifferentiableAt ℂ (fun w : b5_V _ u.filtration ↦ -w) z :=
      differentiableAt_id.neg
    have hg : DifferentiableAt ℂ (fun w ↦ Ga (-w)) z :=
      (hGa.differentiableAt ((ComplexRosatiCocycleCover.isOpen_domain u _).mem_nhds
        (hu z))).comp z hn
    have hb : DifferentiableAt ℂ Gb z :=
      hGb.differentiableAt ((ComplexRosatiCocycleCover.isOpen_domain u _).mem_nhds hz)
    have hginv : DifferentiableAt ℂ (fun w ↦ (Ga (-w))⁻¹) z := hg.inv hGa0
    have hd : DifferentiableAt ℂ (fun w ↦ Gb w * (Ga (-w))⁻¹) z := hb.mul hginv
    refine hd.congr_of_eventuallyEq ?_
    filter_upwards [((ComplexRosatiCocycleCover.isOpen_domain u (anOpen W)).preimage
      continuous_neg).mem_nhds (hu z)] with w hw
    rw [ha F w hw, div_eq_mul_inv]
    exact congrArg₂ (· * ·) (hvb ⟨w, (hpre W w).2 hw⟩) (congrArg (·⁻¹) (hva ⟨-w, hw⟩))
  · intro z
    exact div_ne_zero (frame_coordinate_ne_zero (hM.pullback φ.left) hdiff hne h' _ _)
      (frame_coordinate_ne_zero hM hdiff hne h _ _)
  · intro l z
    let W := U (x z)
    let F := (E (x z)).some
    let period := b5_lattice _ u.filtration l
    have hw : -z ∈ u.domain 0 (anOpen W) := hu z
    have hz := (hpre W z).2 hw
    have hs : -(z + period) = -z + b5_lattice _ u.filtration (-l) := by
      rw [neg_add, map_neg]
    have hw' : -(z + period) ∈ u.domain 0 (anOpen W) := hs ▸ (u.shift (-l) ⟨-z, hw⟩).2
    have hshiftA : aval h F (-(z + period)) hw' = e (-l) (-z) * aval h F (-z) hw :=
      (congrArg (h.sections (anOpen W) (frameSection (anFrame F) _ le_rfl)).val
        (Subtype.ext hs)).trans
        ((h.sections (anOpen W) (frameSection (anFrame F) _ le_rfl)).2.2 (-l) ⟨-z, hw⟩)
    have hshiftB : bval φ h' F (z + period) ((hpre _ _).2 hw') = e l z * bval φ h' F z hz :=
      (h'.sections (anOpen (φ.left ⁻¹ᵁ W))
        (frameSection (anFrame (pbFrame φ F)) _ le_rfl)).2.2 l ⟨z, hz⟩
    rw [ha F _ hw', ha F _ hw, hshiftA, hshiftB]
    let b := bval φ h' F z hz
    let d := aval h F (-z) hw
    change (e l z * b / (e (-l) (-z) * d)) * e (-l) (-z) = e l z * (b / d)
    rw [mul_div_mul_comm, mul_right_comm, div_mul_cancel₀ _ (hne (-l) (-z))]
  · intro W s z hz hneg
    let V := W ⊓ U (x z)
    let F := (E (x z)).some
    have hVW : V ≤ W := inf_le_left
    have hVU : V ≤ U (x z) := inf_le_right
    let t := M.val.map (homOfLE hVW).op s
    have hnegV : -z ∈ u.domain 0 (anOpen V) := ⟨hneg, hu z⟩
    have hzV := (hpre V z).2 hnegV
    let P := (Scheme.Modules.pullback φ.left).obj M
    have hrb : pbUnit φ M V t =
        P.val.map (homOfLE ((Opens.map φ.left.base).monotone hVW)).op
          (pbUnit φ M W s) :=
      PresheafOfModules.naturality_apply
        ((SheafOfModules.pullbackPushforwardAdjunction.{0} φ.left.toRingCatSheafHom).unit.app
          M).val (homOfLE hVW).op s
    letI : (SheafOfModules.pushforward.{0} (F := Opens.map (analyticToZariski X))
        (anRingMap (X := X))).IsRightAdjoint :=
      RingedPullbackFrameProofs.pushforwardIsRightAdjoint (analyticToZariski X) (anRingMap (X := X))
    have hra (Q : X.left.Modules) {A B : X.left.Opens} (hAB : A ≤ B) (m : Γ(Q, B)) :
        anUnit Q A (Q.val.map (homOfLE hAB).op m) =
          ((analytifyModules X).obj Q).val.map
            (homOfLE ((Opens.map (analyticToZariski X)).monotone hAB)).op (anUnit Q B m) :=
      PresheafOfModules.naturality_apply
        ((SheafOfModules.pullbackPushforwardAdjunction.{0} (anRingMap (X := X))).unit.app
          Q).val (homOfLE hAB).op m
    refine (congrArg (fun b ↦ (h.sections (anOpen (φ.left ⁻¹ᵁ W)) b).val ⟨z, hz⟩)
      (anUnit_map i.hom (φ.left ⁻¹ᵁ W) (pbUnit φ M W s)).symm).trans ?_
    change (h'.sections _ (anUnit P _ (pbUnit φ M W s))).val ⟨z, hz⟩ =
      a z * (h.sections _ (anUnit M W s)).val ⟨-z, hneg⟩
    have hpVW := (Opens.map φ.left.base).monotone hVW
    have hpb := (congrArg (anUnit P (φ.left ⁻¹ᵁ V)) hrb).trans
      (hra P hpVW (pbUnit φ M W s))
    have hl := (h'.restrict ((Opens.map (analyticToZariski X)).monotone hpVW)
      (anUnit P (φ.left ⁻¹ᵁ W) (pbUnit φ M W s)) ⟨z, hzV⟩).symm.trans
        (congrArg (fun b ↦ (h'.sections (anOpen (φ.left ⁻¹ᵁ V)) b).val ⟨z, hzV⟩) hpb.symm)
    have hr := (h.restrict ((Opens.map (analyticToZariski X)).monotone hVW)
      (anUnit M W s) ⟨-z, hnegV⟩).symm.trans
        (congrArg (fun b ↦ (h.sections (anOpen V) b).val ⟨-z, hnegV⟩) (hra M hVW s).symm)
    refine hl.trans (Eq.trans ?_ (congrArg (a z * ·) hr.symm))
    let coeff := localSheafFrameCoordinate F V hVU t
    let c := Point.evaluate V coeff (u.cover (-z))
    let h₁ := (Opens.map (analyticToZariski X)).monotone hVU
    let h₂ := (Opens.map (analyticToZariski X)).monotone ((Opens.map φ.left.base).monotone hVU)
    have hc₁ : ComplexRosatiCocycleUnit.unitValue u
        (frameCoeff (anFrame F) (anOpen V) h₁ (anUnit M V t)) ⟨-z, hnegV⟩ = c := by
      refine (congrArg (fun q ↦ ComplexRosatiCocycleUnit.unitValue u q ⟨-z, hnegV⟩)
        (frameCoeff_anFrame_anUnit F V hVU t)).trans ?_
      simpa only [add_zero] using unitValue_analytify V coeff ⟨-z, hnegV⟩
    have hc₂ : ComplexRosatiCocycleUnit.unitValue u
        (frameCoeff (anFrame (pbFrame φ F)) (anOpen (φ.left ⁻¹ᵁ V)) h₂
          (anUnit P (φ.left ⁻¹ᵁ V) (pbUnit φ M V t))) ⟨z, hzV⟩ = c := by
      have hc := (frameCoeff_anFrame_anUnit (pbFrame φ F) (φ.left ⁻¹ᵁ V)
        ((Opens.map φ.left.base).monotone hVU) (pbUnit φ M V t)).trans
        (congrArg (fun b ↦ (analytificationRingMap X).hom.app (op (φ.left ⁻¹ᵁ V)) b)
          (localSheafFrameCoordinate_pbFrame_pbUnit φ F V hVU t))
      refine (congrArg (fun q ↦ ComplexRosatiCocycleUnit.unitValue u q ⟨z, hzV⟩) hc).trans ?_
      simpa only [add_zero, hφ] using unitValue_analytify_pullback (φ := φ) V coeff ⟨z, hzV⟩
    have hdne := frame_coordinate_ne_zero hM hdiff hne h (anFrame F) ⟨-z, hu z⟩
    let b := bval φ h' F z ((hpre _ _).2 (hu z))
    let d := aval h F (-z) (hu z)
    calc
      _ = c * b :=
        (sections_eq_mul_frame h' (anFrame (pbFrame φ F)) h₂ _ ⟨z, hzV⟩).trans
          (congrArg (· * b) hc₂)
      _ = a z * (c * d) := by
        rw [ha F z (hu z)]
        change c * b = (b / d) * (c * d)
        rw [mul_left_comm (b / d), div_mul_cancel₀ _ hdne]
      _ = _ := (congrArg (a z * ·)
        ((sections_eq_mul_frame h (anFrame F) h₁ _ ⟨-z, hnegV⟩).trans
          (congrArg (· * d) hc₁))).symm

end Sections

section Fibre

open Scheme.Modules (pullback pullbackComp pullbackCongr pullbackPushforwardAdjunction)

private noncomputable abbrev pullSection {S Y : Scheme} (p : S ⟶ Y) {M : Y.Modules}
    {W : Y.Opens} (V : S.Opens) (hV : V ≤ p ⁻¹ᵁ W) (s : Γ(M, W)) :
    Γ((pullback p).obj M, V) :=
  ((pullback p).obj M).presheaf.map (homOfLE hV).op
    (((pullbackPushforwardAdjunction p).unit.app M).app W s)

private theorem pullSection_congr {S Y : Scheme} {p q : S ⟶ Y} (hpq : p = q)
    {M : Y.Modules} {W : Y.Opens} {V : S.Opens} (hp : V ≤ p ⁻¹ᵁ W) (hq : V ≤ q ⁻¹ᵁ W)
    (s : Γ(M, W)) :
    ((pullbackCongr hpq).hom.app M).app V (pullSection p V hp s) = pullSection q V hq s := by
  subst q
  simp only [pullbackCongr, eqToIso.hom, eqToHom_refl, NatTrans.id_app, Scheme.Modules.Hom.id_app]
  rfl

private theorem pullSection_comp {S Y Z : Scheme} (p : S ⟶ Y) (f : Y ⟶ Z)
    {M : Z.Modules} {W : Z.Opens} {V : S.Opens} (hV : V ≤ (p ≫ f) ⁻¹ᵁ W)
    (s : Γ(M, W)) :
    ((pullbackComp p f).inv.app M).app V (pullSection (p ≫ f) V hV s) =
      pullSection p (W := f ⁻¹ᵁ W) V hV
        (((pullbackPushforwardAdjunction f).unit.app M).app W s) := by
  have h := unit_conjugateEquiv ((pullbackPushforwardAdjunction f).comp
    (pullbackPushforwardAdjunction p)) (pullbackPushforwardAdjunction (p ≫ f))
    (pullbackComp p f).inv M
  rw [Scheme.Modules.conjugateEquiv_pullbackComp_inv, Adjunction.comp_unit_app] at h
  have happ := congrArg (fun g ↦ Scheme.Modules.Hom.app g W s) h
  let t := ((pullbackPushforwardAdjunction (p ≫ f)).unit.app M).val.app (op W) s
  have hn := PresheafOfModules.naturality_apply ((pullbackComp p f).inv.app M).val
    (homOfLE hV).op t
  exact hn.trans (congrArg (fun b ↦ ((pullback p).obj ((pullback f).obj M)).val.map
    (homOfLE hV).op b) happ.symm)

private theorem pullSection_map {S Y : Scheme} (p : S ⟶ Y) {M N : Y.Modules}
    (i : M ⟶ N) {W : Y.Opens} {V : S.Opens} (hV : V ≤ p ⁻¹ᵁ W) (s : Γ(M, W)) :
    ((pullback p).map i).app V (pullSection p V hV s) =
      pullSection p V hV (i.app W s) := by
  have h := (pullbackPushforwardAdjunction p).unit.naturality i
  have happ := congrArg (fun g ↦ Scheme.Modules.Hom.app g W s) h
  let t := ((pullbackPushforwardAdjunction p).unit.app M).val.app (op W) s
  have hn := PresheafOfModules.naturality_apply ((pullback p).map i).val (homOfLE hV).op t
  exact hn.trans (congrArg (fun b ↦ ((pullback p).obj N).val.map (homOfLE hV).op b)
    happ.symm)

private theorem pullSection_restrict {S Y : Scheme} (p : S ⟶ Y) {M : Y.Modules}
    {U W : Y.Opens} (hUW : U ≤ W) {V : S.Opens} (hV : V ≤ p ⁻¹ᵁ U)
    (s : Γ(M, W)) :
    pullSection p V hV (M.presheaf.map (homOfLE hUW).op s) =
      pullSection p V (hV.trans ((Opens.map p.base).monotone hUW)) s := by
  let unitMap := (pullbackPushforwardAdjunction p).unit.app M
  let P := (pullback p).obj M
  let j := (Opens.map p.base).map (homOfLE hUW)
  have hn : unitMap.val.app (op U) (M.val.map (homOfLE hUW).op s) =
      P.val.map j.op (unitMap.val.app (op W) s) :=
    PresheafOfModules.naturality_apply unitMap.val (homOfLE hUW).op s
  refine (congrArg (fun b ↦ P.val.map (homOfLE hV).op b) hn).trans ?_
  exact (P.val.map_comp_apply j.op (homOfLE hV).op (unitMap.val.app (op W) s)).symm

private theorem pullSection_smul {S Y : Scheme} (p : S ⟶ Y) {M : Y.Modules}
    {W : Y.Opens} {V : S.Opens} (hV : V ≤ p ⁻¹ᵁ W) (r : Γ(Y, W)) (s : Γ(M, W)) :
    pullSection p V hV (r • s) = p.appLE W V hV r • pullSection p V hV s := by
  let unitMap := (pullbackPushforwardAdjunction p).unit.app M
  let P := (pullback p).obj M
  let raw (m : Γ(M, W)) : Γ(P, p ⁻¹ᵁ W) := unitMap.val.app (op W) m
  have hn : raw (r • s) = p.app W r • raw s :=
    (unitMap.val.app (op W)).hom.map_smul r s
  refine (congrArg (fun b ↦ P.val.map (homOfLE hV).op b) hn).trans ?_
  exact Scheme.Modules.map_smul P (homOfLE hV) (p.app W r) (raw s)

private theorem fixedAction_pullSection {S Y : Scheme} (p : S ⟶ Y) (f : Y ⟶ Y)
    (hp : p ≫ f = p) (L : Line Y) (i : (pullback f).obj L.module ≅ L.module)
    {W : Y.Opens} {V : S.Opens} (hV : V ≤ p ⁻¹ᵁ W) (hV' : V ≤ p ⁻¹ᵁ (f ⁻¹ᵁ W))
    (s : Γ(L.module, W)) :
    (fixedLineAction L f p hp i).hom.app V (pullSection p V hV s) =
      pullSection p V hV' (i.hom.app _ (((pullbackPushforwardAdjunction f).unit.app
        L.module).app W s)) := by
  change ((((pullbackCongr hp).app L.module).inv ≫
    ((pullbackComp p f).app L.module).inv ≫ (pullback p).map i.hom).app V) _ = _
  simp only [Scheme.Modules.Hom.comp_app, ConcreteCategory.comp_apply]
  have hc : ((pullbackCongr hp).app L.module).inv = (pullbackCongr hp.symm).hom.app L.module := by
    generalize hq : p ≫ f = q at hp ⊢
    subst q
    rfl
  rw [hc, pullSection_congr hp.symm hV hV']
  refine (congrArg (((pullback p).map i.hom).app V)
    (pullSection_comp p f hV' s)).trans ?_
  exact pullSection_map p i.hom hV' (((pullbackPushforwardAdjunction f).unit.app L.module).app W s)

private theorem frame_on_complex_spec (L : Line (Spec ↧ℂ)) :
    Nonempty (L.module ≅ unit (Spec ↧ℂ)) := by
  let S := Spec (CommRingCat.of ℂ)
  let x : S := IsLocalRing.closedPoint ℂ
  obtain ⟨U, hx, ⟨F⟩⟩ := L.trivial x
  haveI : Subsingleton S := inferInstanceAs (Subsingleton (PrimeSpectrum ℂ))
  have hU : U = ⊤ := top_unique fun y _ ↦ (Subsingleton.elim x y) ▸ hx
  subst U
  let j := Scheme.topIso S
  let E := ((Scheme.Modules.restrictFunctorIsoPullback j.hom).app L.module).symm ≪≫ F
  exact ⟨((Scheme.Modules.pullbackId S).app L.module).symm ≪≫
    (ModulesPullbackTriv.pc j.inv j.hom _ j.inv_hom_id L.module).symm ≪≫
    (pullback j.inv).mapIso E ≪≫ pullbackUnit j.inv⟩

private theorem fixedScalar_of_generator {Y : Scheme} (L : Line Y) (f : Y ⟶ Y)
    (i : (pullback f).obj L.module ≅ L.module) (p : Spec ↧ℂ ⟶ Y) (hp : p ≫ f = p)
    (g : Γ((L.pullback p).module, ⊤)) (hg : g ≠ 0) (r : Γ(Spec ↧ℂ, ⊤))
    (hr : (fixedLineAction L f p hp i).hom.app ⊤ g = r • g) :
    fixedLineActionHasScalar L f p hp i ((Scheme.ΓSpecIso ↧ℂ).hom r) := by
  obtain ⟨E⟩ := frame_on_complex_spec (L.pullback p)
  refine ⟨E, congrArg (fun t : Γ(Spec ↧ℂ, ⊤) ↦ (Scheme.ΓSpecIso ↧ℂ).hom t) ?_⟩
  let A := fixedLineAction L f p hp i
  let v : Γ(Spec ↧ℂ, ⊤) := E.hom.app ⊤ g
  have hEg : E.inv.app ⊤ v = g := by
    rw [show v = E.hom.app ⊤ g from rfl, ← ConcreteCategory.comp_apply,
      ← Scheme.Modules.Hom.comp_app, E.hom_inv_id, Scheme.Modules.Hom.id_app]
    rfl
  have hv : v ≠ 0 := by
    intro hv
    have hz := (congrArg (fun t : Γ(Spec ↧ℂ, ⊤) ↦ E.inv.val.app (op ⊤) t) hv).trans
      ((E.inv.val.app (op ⊤)).hom.map_zero)
    exact hg (hEg.symm.trans hz)
  have h : unitEndLinear (E.symm ≪≫ A ≪≫ E).hom ⊤ v = r * v := by
    change E.hom.app ⊤ (A.hom.app ⊤ (E.inv.app ⊤ v)) = r * v
    rw [hEg, hr, Scheme.Modules.Hom.app_smul]
    rfl
  rw [unitEnd_app] at h
  exact mul_left_cancel₀ hv (h.trans (mul_comm r v))

end Fibre

private theorem fixedFibre_inversion_comparison
    {X : Over (Spec ↧ℂ)} [IsIntegral X.left] [Smooth X.hom] [IsProjective X.hom]
    (u : MarkedUniformization X) (φ : X ⟶ X) (L : Line X.left)
    (hL : Scheme.Modules.IsInvertible L.module)
    (i : (Scheme.Modules.pullback φ.left).obj L.module ≅ L.module)
    {e : (Fin u.rank → ℤ) → b5_V (Fin u.rank → ℤ) u.filtration → ℂ}
    (hdiff : ∀ l, Differentiable ℂ (e l)) (hne : ∀ l z, e l z ≠ 0)
    (h : HasCocycleCoordinates X L.module u e)
    (a : b5_V (Fin u.rank → ℤ) u.filtration → ℂ)
    (hcompare : ∀ (W : X.left.Opens) (s : Γ(L.module, W)) (z : b5_V _ u.filtration)
      (hz : z ∈ u.domain 0 (anOpen (φ.left ⁻¹ᵁ W))) (hneg : -z ∈ u.domain 0 (anOpen W)),
      (h.sections (anOpen (φ.left ⁻¹ᵁ W))
        (anUnit L.module _ (i.hom.app _ (pbUnit φ L.module W s)))).val ⟨z, hz⟩ =
        a z * (h.sections (anOpen W) (anUnit L.module W s)).val ⟨-z, hneg⟩)
    (p : ComplexPoint X) (hp : p.left ≫ φ.left = p.left)
    (z : b5_V (Fin u.rank → ℤ) u.filtration) (hpz : p = u.cover z)
    (m : Fin u.rank → ℤ) (hm : -z = z + b5_lattice _ u.filtration m) :
    fixedLineActionHasScalar L φ.left p.left hp i (a z * e m z) := by
  obtain ⟨W, hpW, ⟨E⟩⟩ := exists_algFrame hL p.underlying
  let U := φ.left ⁻¹ᵁ W
  let V := W ⊓ U
  have hVW : V ≤ W := inf_le_left
  have hVU : V ≤ U := inf_le_right
  have hφp : Point.map φ p = p := Over.OverMorphism.ext hp
  have hpU : p.underlying ∈ U := by
    change (Point.map φ p).underlying ∈ W
    rw [hφp]
    exact hpW
  have hpV : p.underlying ∈ V := ⟨hpW, hpU⟩
  have hzV : z ∈ u.domain 0 (anOpen V) :=
    ComplexRosatiCocycleUnit.domain_mem_of_cover u (hpz ▸ hpV)
  have hzW : z ∈ u.domain 0 (anOpen W) := hVW hzV
  have hzU : z ∈ u.domain 0 (anOpen U) := hVU hzV
  have hnegW : -z ∈ u.domain 0 (anOpen W) := hm ▸ (u.shift m ⟨z, hzW⟩).2
  have htopW := (Scheme.preimage_eq_top_of_closedPoint_mem p.left hpW).ge
  have htopU := (Scheme.preimage_eq_top_of_closedPoint_mem p.left hpU).ge
  have htopV := (Scheme.preimage_eq_top_of_closedPoint_mem p.left hpV).ge
  let σ := localFrameSection E
  let τ := i.hom.app U (pbUnit φ L.module W σ)
  let τV := L.module.presheaf.map (homOfLE hVU).op τ
  let σV := L.module.presheaf.map (homOfLE hVW).op σ
  let coeff : Γ(X.left, V) := localSheafFrameCoordinate E V hVW τV
  have hτV : τV = coeff • σV := by
    apply (localSheafFrameCoordinate E V hVW).injective
    symm
    refine ((localSheafFrameCoordinate E V hVW).map_smul coeff σV).trans ?_
    exact (congrArg (coeff • ·) (localFrameSection_restrict E V hVW)).trans (mul_one coeff)
  let g := pullSection p.left ⊤ htopW σ
  let F := StageTwo.AnalyticPullback.pullbackFrame p.left.base p.left.toRingCatSheafHom W E
  let σp := ((Scheme.Modules.pullbackPushforwardAdjunction p.left).unit.app L.module).app W σ
  have hσp : localSheafFrameCoordinate F (p.left ⁻¹ᵁ W) le_rfl σp =
      (1 : Γ(Spec ↧ℂ, p.left ⁻¹ᵁ W)) := by
    refine (RingedPullbackFrame.localSheafFrameCoordinate_pullbackFrame p.left.base
      p.left.toRingCatSheafHom E W le_rfl σ).trans ?_
    exact (congrArg (fun t : Γ(X.left, W) ↦ p.left.app W t)
      (localFrameSection_coordinate E)).trans ((p.left.app W).hom.map_one)
  have hg : g ≠ 0 := by
    have hc : localSheafFrameCoordinate F ⊤ htopW g = (1 : Γ(Spec ↧ℂ, ⊤)) := by
      change localSheafFrameCoordinate F ⊤ htopW
        (((L.pullback p.left).module).presheaf.map (homOfLE htopW).op σp) = _
      refine (localSheafFrameCoordinate_restrict F _ _ le_rfl htopW htopW σp).trans ?_
      exact (congrArg ((Spec ↧ℂ).presheaf.map (homOfLE htopW).op) hσp).trans (map_one _)
    intro hg
    let coord := localSheafFrameCoordinate F ⊤ htopW
    have hz : (0 : Γ(Spec ↧ℂ, ⊤)) = 1 :=
      (coord.map_zero).symm.trans ((congrArg coord hg).symm.trans hc)
    have hzero : (0 : ℂ) = 1 := by
      simpa only [map_zero, map_one] using
        (congrArg (fun t : Γ(Spec ↧ℂ, ⊤) ↦ (Scheme.ΓSpecIso ↧ℂ).hom t) hz)
    exact zero_ne_one hzero
  have haction : (fixedLineAction L φ.left p.left hp i).hom.app ⊤ g =
      p.left.appLE V ⊤ htopV coeff • g := by
    let pullV (s : Γ(L.module, V)) : Γ((L.pullback p.left).module, ⊤) :=
      pullSection p.left ⊤ htopV s
    have happ : (fixedLineAction L φ.left p.left hp i).hom.app ⊤ g =
        pullSection p.left (M := L.module) ⊤ htopU τ :=
      fixedAction_pullSection p.left φ.left hp L i htopW htopU σ
    have hrτ : pullSection p.left (M := L.module) ⊤ htopU τ = pullV τV :=
      (pullSection_restrict p.left hVU htopV τ).symm
    have hsτ : pullV (coeff • σV) = p.left.appLE V ⊤ htopV coeff • pullV σV :=
      pullSection_smul p.left htopV coeff σV
    have hrσ : pullV σV = g := pullSection_restrict p.left hVW htopV σ
    exact happ.trans (hrτ.trans ((congrArg pullV hτV).trans
      (hsτ.trans (congrArg (p.left.appLE V ⊤ htopV coeff • ·) hrσ))))
  have hscalar := fixedScalar_of_generator L φ.left i p.left hp g hg _ haction
  have heval : (Scheme.ΓSpecIso ↧ℂ).hom (p.left.appLE V ⊤ htopV coeff) =
      Point.evaluate V coeff p := by
    rw [Point.evaluate, dif_pos hpV]
    exact (DFunLike.congr_fun (congrArg CommRingCat.Hom.hom
      (Scheme.germ_stalkClosedPointTo p.left V hpV)) coeff).symm
  rw [heval] at hscalar
  have hσ : anUnit L.module W σ = frameSection (anFrame E) (anOpen W) le_rfl := by
    apply frameCoeff_injective (anFrame E) (anOpen W) le_rfl
    rw [frameCoeff_frameSection]
    exact frameCoeff_anFrame_anUnit_of_eq_one E W le_rfl σ (localFrameSection_coordinate E)
  have hτ : (h.sections (anOpen U) (anUnit L.module U τ)).val ⟨z, hzU⟩ =
      Point.evaluate V coeff p * aval h E z hzW := by
    letI : (SheafOfModules.pushforward.{0} (F := Opens.map (analyticToZariski X))
        (anRingMap (X := X))).IsRightAdjoint :=
      RingedPullbackFrameProofs.pushforwardIsRightAdjoint (analyticToZariski X) (anRingMap (X := X))
    have hn : anUnit L.module V τV = ((analytifyModules X).obj L.module).val.map
        (homOfLE ((Opens.map (analyticToZariski X)).monotone hVU)).op
          (anUnit L.module U τ) :=
      PresheafOfModules.naturality_apply
        ((SheafOfModules.pullbackPushforwardAdjunction.{0} (anRingMap (X := X))).unit.app
          L.module).val (homOfLE hVU).op τ
    refine (h.restrict ((Opens.map (analyticToZariski X)).monotone hVU) _ ⟨z, hzV⟩).symm.trans
      ((congrArg (fun b ↦ (h.sections (anOpen V) b).val ⟨z, hzV⟩) hn.symm).trans ?_)
    refine (sections_eq_mul_frame h (anFrame E) ((Opens.map (analyticToZariski X)).monotone hVW)
      (anUnit L.module V τV) ⟨z, hzV⟩).trans (congrArg (· * aval h E z hzW) ?_)
    refine (congrArg (fun b ↦ ComplexRosatiCocycleUnit.unitValue u b ⟨z, hzV⟩)
      (frameCoeff_anFrame_anUnit E V hVW τV)).trans ?_
    simpa only [add_zero, ← hpz] using unitValue_analytify V coeff ⟨z, hzV⟩
  have hshift : aval h E (-z) hnegW = e m z * aval h E z hzW :=
    (congrArg (h.sections (anOpen W) (frameSection (anFrame E) _ le_rfl)).val
      (Subtype.ext hm)).trans
      ((h.sections (anOpen W) (frameSection (anFrame E) _ le_rfl)).2.2 m ⟨z, hzW⟩)
  have hv := frame_coordinate_ne_zero hL hdiff hne h (anFrame E) ⟨z, hzW⟩
  have hc : Point.evaluate V coeff p = a z * e m z := by
    apply mul_right_cancel₀ hv
    exact hτ.symm.trans ((hcompare W σ z hzU hnegW).trans
      ((congrArg (fun b ↦ a z * (h.sections (anOpen W) b).val ⟨-z, hnegW⟩) hσ).trans
        ((congrArg (a z * ·) hshift).trans (mul_assoc _ _ _).symm)))
  exact hc ▸ hscalar

private theorem exists_cocycleInversionMultiplier
    {X : Over (Spec ↧ℂ)} [GrpObj X] [IsIntegral X.left] [Smooth X.hom] [IsProjective X.hom]
    (u : MarkedUniformization X) (φ : X ⟶ X) (L : Line X.left)
    (i : (Scheme.Modules.pullback φ.left).obj L.module ≅ L.module)
    (hφ : ∀ z, Point.map φ (u.cover z) = u.cover (-z))
    (hcov0 : u.cover 0 = (1 : ComplexPoint X))
    (h0 : (1 : ComplexPoint X).left ≫ φ.left = (1 : ComplexPoint X).left)
    (hnormal : fixedLineAction L φ.left (1 : ComplexPoint X).left h0 i = Iso.refl _)
    {e : (Fin u.rank → ℤ) → b5_V (Fin u.rank → ℤ) u.filtration → ℂ}
    (hdiff : ∀ l, Differentiable ℂ (e l)) (hne : ∀ l z, e l z ≠ 0) (he0 : e 0 0 = 1)
    (h : HasCocycleCoordinates X L.module u e) :
    ∃ a : b5_V (Fin u.rank → ℤ) u.filtration → ℂ,
      Differentiable ℂ a ∧ (∀ z, a z ≠ 0) ∧ a 0 = 1 ∧
      (∀ l z, a (z + b5_lattice _ u.filtration l) * e (-l) (-z) = e l z * a z) ∧
      (∀ (W : X.left.Opens) (s : Γ(L.module, W)) (z : b5_V _ u.filtration)
          (hz : z ∈ u.domain 0 (anOpen (φ.left ⁻¹ᵁ W))) (hneg : -z ∈ u.domain 0 (anOpen W)),
        (h.sections (anOpen (φ.left ⁻¹ᵁ W))
          (anUnit L.module _ (i.hom.app _ (pbUnit φ L.module W s)))).val ⟨z, hz⟩ =
          a z * (h.sections (anOpen W) (anUnit L.module W s)).val ⟨-z, hneg⟩) ∧
      ∀ (p : ComplexPoint X) (hp : p.left ≫ φ.left = p.left)
        (z : b5_V _ u.filtration), p = u.cover z →
        ∀ m, -z = z + b5_lattice _ u.filtration m →
          fixedLineActionHasScalar L φ.left p.left hp i (a z * e m z) := by
  have hL : Scheme.Modules.IsInvertible L.module := by
    refine ⟨fun x ↦ ?_⟩
    obtain ⟨W, hx, ⟨E⟩⟩ := L.trivial x
    exact ⟨W, hx, ⟨((Scheme.Modules.restrictFunctorIsoPullback W.ι).app L.module).symm ≪≫ E⟩⟩
  obtain ⟨a, ha, hane, hs, hcompare⟩ := sections_inversion_comparison φ hφ hL i hdiff hne h
  have hfixed := fixedFibre_inversion_comparison u φ L hL i hdiff hne h a hcompare
  have hnorm : a 0 = 1 := by
    obtain ⟨E, hE⟩ := hfixed (1 : ComplexPoint X) h0 0 hcov0.symm 0
      (by rw [neg_zero, map_zero, add_zero])
    rw [hnormal, Iso.refl_trans, Iso.symm_self_id, frameScalar_refl, Units.val_one,
      map_one, he0, mul_one] at hE
    exact hE.symm
  exact ⟨a, ha, hane, hnorm, hs, hcompare, hfixed⟩

theorem exists_inversionMultiplier_aux
    (X : Over (Spec ↧ℂ)) [GrpObj X] [IsCommMonObj X] [IsIntegral X.left]
    [Smooth X.hom] [IsProjective X.hom] (L : Line X.left)
    (ιL : (Scheme.Modules.pullback ι[X].left).obj L.module ≅ L.module)
    (hnormal : ∃ h0 : η[X].left ≫ ι[X].left = η[X].left,
      fixedLineAction L ι[X].left η[X].left h0 ιL = Iso.refl _) :
    let u := markedUniformization X
    ∀ (χ : AddChar (Fin u.rank → ℤ) ℂ)
      (coords : HasCocycleCoordinates X L.module u (fun l _ ↦ χ l)),
      ∃ a : b5_V (Fin u.rank → ℤ) u.filtration → ℂ,
        Differentiable ℂ a ∧ (∀ z, a z ≠ 0) ∧ a 0 = 1 ∧
        (∀ l z, a (z + b5_lattice _ u.filtration l) * χ (-l) = χ l * a z) ∧
        (∀ (W : X.left.Opens) (s : Γ(L.module, W)) (z : b5_V _ u.filtration)
            (hz : z ∈ u.domain 0 (anOpen (ι[X].left ⁻¹ᵁ W)))
            (hneg : -z ∈ u.domain 0 (anOpen W)),
          (coords.sections (anOpen (ι[X].left ⁻¹ᵁ W))
            (anUnit L.module _ (ιL.hom.app _ (pbUnit ι[X] L.module W s)))).val ⟨z, hz⟩ =
            a z * (coords.sections (anOpen W) (anUnit L.module W s)).val ⟨-z, hneg⟩) ∧
        ∀ (l : Fin u.rank → ℤ) (p : ComplexPoint X) (hp : p.left ≫ ι[X].left = p.left),
        p = u.cover ((2 : ℂ)⁻¹ • b5_lattice _ u.filtration l) →
        fixedLineActionHasScalar L ι[X].left p.left hp ιL
          (inversionHalfPeriodMultiplier χ (a ((2 : ℂ)⁻¹ • b5_lattice _ u.filtration l)) l) := by
  intro u χ coords
  have hcov0 : u.cover 0 = (1 : ComplexPoint X) := by
    have h := markedUniformization_cover_add X 0 0
    rw [zero_add] at h
    exact (mul_left_cancel ((mul_one (u.cover 0)).trans h)).symm
  have hne (l : Fin u.rank → ℤ) (_ : b5_V _ u.filtration) : χ l ≠ 0 := by
    have hone : χ l * χ (-l) = 1 := by
      rw [← χ.map_add_eq_mul, add_neg_cancel, χ.map_zero_eq_one]
    exact left_ne_zero_of_mul (hone.symm ▸ one_ne_zero)
  obtain ⟨h0, hn⟩ := hnormal
  obtain ⟨a, ha, hne', ha0, hs, hcompare, hfixed⟩ :=
    exists_cocycleInversionMultiplier u ι[X] L ιL (cover_inversion X) hcov0 h0 hn
      (fun _ ↦ differentiable_const _) hne χ.map_zero_eq_one coords
  refine ⟨a, ha, hne', ha0, hs, hcompare, ?_⟩
  intro l p hp hpz
  let z := (2 : ℂ)⁻¹ • b5_lattice _ u.filtration l
  have hadd : z + z = b5_lattice _ u.filtration l := by
    rw [← two_smul ℂ z]
    change (2 : ℂ) • ((2 : ℂ)⁻¹ • b5_lattice _ u.filtration l) = _
    rw [smul_smul, mul_inv_cancel₀ (by norm_num : (2 : ℂ) ≠ 0), one_smul]
  have hneg : -z = z + b5_lattice _ u.filtration (-l) := by
    rw [map_neg, ← hadd, neg_add, ← add_assoc, add_neg_cancel, zero_add]
  exact hfixed p hp z hpz (-l) hneg

private theorem normalized_inversion_eq_one
    {X : Over (Spec ↧ℂ)} [IsIntegral X.left] [Smooth X.hom] [IsProjective X.hom]
    (u : MarkedUniformization X) (a : b5_V (Fin u.rank → ℤ) u.filtration → ℂ)
    (ha : Differentiable ℂ a) (ha0 : a 0 = 1)
    (hperiod : ∀ l z, ‖a (z + b5_lattice _ u.filtration l)‖ = ‖a z‖) :
    ∀ z, a z = 1 := by
  classical
  obtain ⟨b, hb⟩ := b5_lattice_real_basis (Fin u.rank → ℤ) u.filtration u.weightOne
  let R : ℝ := ∑ i, ‖b i‖
  have hcompact := isCompact_closedBall (0 : b5_V (Fin u.rank → ℤ) u.filtration) R
  obtain ⟨C, hC⟩ := hcompact.exists_bound_of_continuousOn ha.continuous.continuousOn
  have hbounded : Bornology.IsBounded (Set.range a) := by
    refine isBounded_iff_forall_norm_le.mpr ⟨C, ?_⟩
    rintro _ ⟨z, rfl⟩
    have hfloor : (ZSpan.floor b z : b5_V (Fin u.rank → ℤ) u.filtration) ∈
        (b5_lattice (Fin u.rank → ℤ) u.filtration).range :=
      hb ▸ (ZSpan.floor b z).property
    obtain ⟨l, hl⟩ := LinearMap.mem_range.mp hfloor
    have hz : ZSpan.fract b z + b5_lattice _ u.filtration l = z := by
      rw [hl, ZSpan.fract_apply, sub_add_cancel]
    have hball : ZSpan.fract b z ∈ Metric.closedBall 0 R :=
      mem_closedBall_zero_iff.mpr (ZSpan.norm_fract_le b z)
    rw [← hz, hperiod]
    exact hC _ hball
  obtain ⟨c, hc⟩ := ha.exists_eq_const_of_bounded hbounded
  intro z
  exact (congrFun hc z).trans ((congrFun hc 0).symm.trans ha0)

private theorem fixedLineAction_scalar_unique {Y : Scheme} (L : Line Y) (i : Y ⟶ Y)
    (p : Spec ↧ℂ ⟶ Y) (hp : p ≫ i = p) (φ : (Scheme.Modules.pullback i).obj L.module ≅ L.module)
    {c d : ℂ} (hc : fixedLineActionHasScalar L i p hp φ c)
    (hd : fixedLineActionHasScalar L i p hp φ d) : c = d := by
  obtain ⟨e, he⟩ := hc
  obtain ⟨f, hf⟩ := hd
  let A := e.symm ≪≫ fixedLineAction L i p hp φ ≪≫ e
  let B := f.symm ≪≫ fixedLineAction L i p hp φ ≪≫ f
  let T := e.symm ≪≫ f
  have cancel {V W Z : (Spec ↧ℂ).Modules} (j : V ≅ W) (k : V ≅ Z) :
      j ≪≫ j.symm ≪≫ k = k := by
    rw [← Iso.trans_assoc, Iso.self_symm_id, Iso.refl_trans]
  have hab : A ≪≫ T = T ≪≫ B := by
    simp only [A, B, T, Iso.trans_assoc, cancel]
  have hs := congrArg (fun j ↦ frameScalar j ⊤) hab
  rw [frameScalar_trans, frameScalar_trans, mul_comm (frameScalar T ⊤)] at hs
  exact he.symm.trans ((congrArg (fun r : Γ(Spec ↧ℂ, ⊤)ˣ ↦ (Scheme.ΓSpecIso ↧ℂ).hom r.val)
    (mul_right_cancel hs)).trans hf)

namespace SymmetricFlatLineInversionProofs

/-- In level-one Appell–Humbert coordinates, the normalized inversion acts at a marked
half-period by the semicharacter of the period.
Source: Birkenhake–Lange, *Complex Abelian Varieties*, 2nd ed. (2004), Lemma 4.6.3,
Prop. 4.7.2 and §4.12, Exercise 12 (checked against source). -/
theorem normalizedInversion_scalar_of_cocycle
    {X : Over (Spec ↧ℂ)} [GrpObj X] [IsIntegral X.left]
    [Smooth X.hom] [IsProjective X.hom]
    (u : MarkedUniformization X) (L : Line X.left)
    (i : (Scheme.Modules.pullback ι[X].left).obj L.module ≅ L.module)
    (hφ : ∀ z, Point.map ι[X] (u.cover z) = u.cover (-z))
    (hcov0 : u.cover 0 = (1 : ComplexPoint X))
    (h0 : η[X].left ≫ ι[X].left = η[X].left)
    (hnormal : fixedLineAction L ι[X].left η[X].left h0 i = Iso.refl _)
    (Q : LinearMap.BilinForm ℤ (Fin u.rank → ℤ))
    (hQalt : ∀ v, Q v v = 0)
    (hQiso : ∀ v ∈ u.filtration, ∀ w ∈ u.filtration,
      Q.baseChange ℂ v w = 0)
    (χ : AddChar (Fin u.rank → ℤ) ℂ) (hχ : ∀ l, ‖χ l‖ = 1)
    (coords : HasCharacterFactorCoordinates X L.module u Q χ 1)
    (l : Fin u.rank → ℤ) (p : ComplexPoint X)
    (hp : p.left ≫ ι[X].left = p.left)
    (hhalf : p = u.cover ((2 : ℂ)⁻¹ • b5_lattice _ u.filtration l))
    (c : ℂ) (hc : fixedLineActionHasScalar L ι[X].left p.left hp i c) :
    χ l * (b5_chi _ Q l : ℂ) = c := by
  let f := u.characterFactor Q χ 1
  let H := b5_H (Fin u.rank → ℤ) u.filtration u.weightOne Q
  let period := b5_lattice (Fin u.rank → ℤ) u.filtration
  have hHneg (v w : b5_V _ u.filtration) : H (-v) (-w) = H v w := by
    simp only [H, b5_H, map_neg, LinearMap.neg_apply, neg_neg]
  have hf0 : f 0 0 = 1 := by
    simp only [f, MarkedUniformization.characterFactor, one_smul, χ.map_zero_eq_one,
      pow_one, b5_factor, b5_chi, b5_refinement, map_zero, Finsupp.zero_apply, zero_mul,
      ite_self, Finset.sum_const_zero, Int.cast_zero, mul_zero, Circle.exp_zero,
      Circle.coe_one, b5_H, add_zero, Complex.exp_zero, one_mul]
  have hfnorm (m : Fin u.rank → ℤ) (v : b5_V _ u.filtration) :
      ‖f (-m) (-v)‖ = ‖f m v‖ := by
    simp only [f, MarkedUniformization.characterFactor, one_smul, pow_one, b5_factor,
      norm_mul, hχ, Circle.norm_coe, one_mul, map_neg]
    change ‖Complex.exp ((Real.pi : ℂ) * H (-period m) (-v) +
      (Real.pi : ℂ) / 2 * H (-period m) (-period m))‖ =
      ‖Complex.exp ((Real.pi : ℂ) * H (period m) v +
        (Real.pi : ℂ) / 2 * H (period m) (period m))‖
    rw [hHneg, hHneg]
  let z := (2 : ℂ)⁻¹ • period l
  have hdouble : z + z = period l := by
    rw [← two_smul ℂ z]
    change (2 : ℂ) • ((2 : ℂ)⁻¹ • period l) = _
    rw [smul_smul, mul_inv_cancel₀ (by norm_num : (2 : ℂ) ≠ 0), one_smul]
  have hshiftHalf : -z + period l = z := by
    rw [← hdouble, ← add_assoc, neg_add_cancel, zero_add]
  have hz : H (period l) (-z) = -((2 : ℂ)⁻¹) * H (period l) (period l) := by
    simp only [z, H, b5_H, map_neg, LinearMap.neg_apply, map_smul, LinearMap.smul_apply,
      smul_eq_mul]
    ring
  have hf : f l (-z) = χ l * (b5_chi _ Q l : ℂ) := by
    have hexp : (Real.pi : ℂ) * H (period l) (-z) +
        (Real.pi : ℂ) / 2 * H (period l) (period l) = 0 := by
      rw [hz]
      ring
    simp only [f, MarkedUniformization.characterFactor, one_smul, pow_one]
    change χ l * ((b5_chi _ Q l : ℂ) * Complex.exp
      ((Real.pi : ℂ) * H (period l) (-z) + (Real.pi : ℂ) / 2 * H (period l) (period l))) = _
    rw [hexp, Complex.exp_zero, mul_one]
  have hne := ComplexRosatiCocycleTools.characterFactor_ne_zero u Q χ 1
  obtain ⟨a, ha, _, ha0, hshift, _, hfixed⟩ :=
    exists_cocycleInversionMultiplier u ι[X] L i hφ hcov0 h0 hnormal
      (ComplexRosatiCocycleTools.characterFactor_differentiable u Q χ 1) hne hf0
      (HasCharacterFactorCoordinates.equivCocycle L.module u Q χ 1 coords)
  have haone := normalized_inversion_eq_one u a ha ha0 (fun m w ↦ by
    have hn := congrArg norm (hshift m w)
    rw [norm_mul, norm_mul, hfnorm, mul_comm ‖f m w‖] at hn
    exact mul_right_cancel₀ (norm_ne_zero_iff.mpr (hne m w)) hn)
  have hneg : -z = z + b5_lattice _ u.filtration (-l) := by
    conv_rhs => rw [← hshiftHalf]
    rw [map_neg, add_neg_cancel_right]
  have hsign := hshift l (-z)
  rw [neg_neg, haone, haone, one_mul, mul_one] at hsign
  have hs := hfixed p hp z hhalf (-l) hneg
  rw [haone, one_mul, hsign] at hs
  exact hf.symm.trans (fixedLineAction_scalar_unique L _ _ hp i hs hc)

#print axioms normalizedInversion_scalar_of_cocycle

end SymmetricFlatLineInversionProofs

private theorem cover_fixed_of_halfPeriod
    (X : Over (Spec ↧ℂ)) [GrpObj X] [IsCommMonObj X] [IsIntegral X.left]
    [Smooth X.hom] [IsProjective X.hom] (p : ComplexPoint X)
    (hp : p.left ≫ ι[X].left = p.left) :
    let u := markedUniformization X
    ∃ l : Fin u.rank → ℤ, p = u.cover ((2 : ℂ)⁻¹ • b5_lattice _ u.filtration l) := by
  intro u
  obtain ⟨z, hz⟩ := u.surjective_cover p
  have hfixed : Point.map ι[X] p = p := Over.OverMorphism.ext hp
  have hlifts : u.cover (-z) = u.cover z :=
    (cover_inversion X z).symm.trans ((congrArg (Point.map ι[X]) hz).trans (hfixed.trans hz.symm))
  obtain ⟨l, hl⟩ := (u.fibres (-z) z).mp hlifts
  have hdouble : (2 : ℂ) • z = b5_lattice _ u.filtration l := by
    rw [two_smul]
    conv_lhs => arg 2; rw [hl]
    rw [← add_assoc, add_neg_cancel, zero_add]
  refine ⟨l, hz.symm.trans (congrArg u.cover ?_)⟩
  rw [← hdouble, smul_smul, inv_mul_cancel₀ (by norm_num : (2 : ℂ) ≠ 0), one_smul]

/-- The scalar of a fixed-fibre line automorphism is a unit. -/
theorem fixedLineActionHasScalar_ne_zero
    {Y : Scheme} (L : Line Y) (i : Y ⟶ Y) (p : Spec (CommRingCat.of ℂ) ⟶ Y)
    (hp : p ≫ i = p) (ιL : (Scheme.Modules.pullback i).obj L.module ≅ L.module)
    {c : ℂ} (hc : fixedLineActionHasScalar L i p hp ιL c) : c ≠ 0 := by
  obtain ⟨e, he⟩ := hc
  let ev := (Scheme.ΓSpecIso (CommRingCat.of ℂ)).commRingCatIsoToRingEquiv
  intro hzero
  exact (frameScalar (e.symm ≪≫ fixedLineAction L i p hp ιL ≪≫ e) ⊤).ne_zero
    (ev.injective ((he.trans hzero).trans ev.map_zero.symm))

private theorem fixedLineAction_eq_refl_iff_scalar_eq_one
    {Y : Scheme} (L : Line Y) (i : Y ⟶ Y) (p : Spec (CommRingCat.of ℂ) ⟶ Y)
    (hp : p ≫ i = p) (ιL : (Scheme.Modules.pullback i).obj L.module ≅ L.module)
    {c : ℂ} (hc : fixedLineActionHasScalar L i p hp ιL c) :
    fixedLineAction L i p hp ιL = Iso.refl _ ↔ c = 1 := by
  obtain ⟨e, he⟩ := hc
  constructor
  · intro h
    rw [h, Iso.refl_trans, Iso.symm_self_id, frameScalar_refl, Units.val_one, map_one] at he
    exact he.symm
  · intro h
    let f := e.symm ≪≫ fixedLineAction L i p hp ιL ≪≫ e
    have htop : (frameScalar f ⊤ : Γ(Spec (CommRingCat.of ℂ), ⊤)) = 1 := by
      let ev := (Scheme.ΓSpecIso (CommRingCat.of ℂ)).commRingCatIsoToRingEquiv
      exact ev.injective ((he.trans h).trans ev.map_one.symm)
    have hf : f = Iso.refl _ := by
      apply Iso.ext
      apply SheafOfModules.hom_ext
      apply PresheafOfModules.hom_ext
      intro V
      have hV := congrArg Units.val (frameScalar_restrict f (W := V.unop) le_top)
      have hone : unitEndLinear f.hom V.unop 1 = 1 := by
        change (Spec (CommRingCat.of ℂ)).presheaf.map (homOfLE le_top).op
          (frameScalar f ⊤ : Γ(Spec (CommRingCat.of ℂ), ⊤)) =
            unitEndLinear f.hom V.unop 1 at hV
        rw [← hV, htop, map_one]
      apply ModuleCat.hom_ext
      apply LinearMap.ext
      intro r
      let x : Γ(Spec (CommRingCat.of ℂ), V.unop) := r
      change unitEndLinear f.hom V.unop x = x
      exact (unitEnd_app f.hom V.unop x).trans ((congrArg (x * ·) hone).trans (mul_one x))
    have hc := congrArg (fun g ↦ e ≪≫ g ≪≫ e.symm) hf
    change e ≪≫ (e.symm ≪≫ fixedLineAction L i p hp ιL ≪≫ e) ≪≫ e.symm =
      e ≪≫ Iso.refl _ ≪≫ e.symm at hc
    simp only [Iso.trans_assoc, Iso.self_symm_id, Iso.trans_refl, Iso.refl_trans] at hc
    rwa [← Iso.trans_assoc e e.symm, Iso.self_symm_id, Iso.refl_trans] at hc

theorem inversionMultiplier_eq_char_and_fixedLineAction_iff_aux
    (X : Over (Spec ↧ℂ)) [GrpObj X] [IsCommMonObj X] [IsIntegral X.left]
    [Smooth X.hom] [IsProjective X.hom] (L : Line X.left)
    (ιL : (Scheme.Modules.pullback ι[X].left).obj L.module ≅ L.module) :
    let u := markedUniformization X
    ∀ χ : AddChar (Fin u.rank → ℤ) ℂ, (∀ l, ‖χ l‖ = 1) →
      ∀ a : b5_V (Fin u.rank → ℤ) u.filtration → ℂ,
      Differentiable ℂ a → a 0 = 1 →
      (∀ l z, a (z + b5_lattice _ u.filtration l) * χ (-l) = χ l * a z) →
      (∀ (l : Fin u.rank → ℤ) (p : ComplexPoint X) (hp : p.left ≫ ι[X].left = p.left),
        p = u.cover ((2 : ℂ)⁻¹ • b5_lattice _ u.filtration l) →
        fixedLineActionHasScalar L ι[X].left p.left hp ιL
          (inversionHalfPeriodMultiplier χ (a ((2 : ℂ)⁻¹ • b5_lattice _ u.filtration l)) l)) →
      (∀ l, inversionHalfPeriodMultiplier χ (a ((2 : ℂ)⁻¹ • b5_lattice _ u.filtration l)) l =
        χ l) ∧
      ((∀ (p : ComplexPoint X) (hp : p.left ≫ ι[X].left = p.left),
        fixedLineAction L ι[X].left p.left hp ιL = Iso.refl _) ↔ ∀ l, χ l = 1) := by
  intro u χ hunitary a ha ha0 hshift hcompare
  have haone := normalized_inversion_eq_one u a ha ha0 (fun l z ↦ by
    simpa only [norm_mul, hunitary, mul_one, one_mul] using congrArg norm (hshift l z))
  have hchar (l : Fin u.rank → ℤ) : χ (-l) = χ l := by
    simpa only [haone, one_mul, mul_one] using hshift l 0
  have hscalar (l : Fin u.rank → ℤ) :
      inversionHalfPeriodMultiplier χ (a ((2 : ℂ)⁻¹ • b5_lattice _ u.filtration l)) l =
        χ l := by
    rw [inversionHalfPeriodMultiplier, haone, one_mul, hchar]
  refine ⟨hscalar, ?_⟩
  constructor
  · intro hrefl l
    let z := (2 : ℂ)⁻¹ • b5_lattice _ u.filtration l
    have hdouble : z + z = b5_lattice _ u.filtration l := by
      rw [← two_smul ℂ z]
      change (2 : ℂ) • ((2 : ℂ)⁻¹ • b5_lattice _ u.filtration l) = _
      rw [smul_smul, mul_inv_cancel₀ (by norm_num : (2 : ℂ) ≠ 0), one_smul]
    have hp : (u.cover z).left ≫ ι[X].left = (u.cover z).left := by
      have hlifts : u.cover (-z) = u.cover z := (u.fibres (-z) z).mpr
        ⟨l, by rw [← hdouble, ← add_assoc, neg_add_cancel, zero_add]⟩
      exact congrArg (fun q : ComplexPoint X ↦ q.left) ((cover_inversion X z).trans hlifts)
    have hc : fixedLineActionHasScalar L ι[X].left (u.cover z).left hp ιL (χ l) :=
      hscalar l ▸ hcompare l (u.cover z) hp rfl
    exact (fixedLineAction_eq_refl_iff_scalar_eq_one L _ _ hp ιL hc).mp (hrefl _ hp)
  · intro htrivial p hp
    obtain ⟨l, hl⟩ := cover_fixed_of_halfPeriod X p hp
    have hc : fixedLineActionHasScalar L ι[X].left p.left hp ιL (χ l) :=
      hscalar l ▸ hcompare l p hp hl
    exact (fixedLineAction_eq_refl_iff_scalar_eq_one L _ _ hp ιL hc).mpr (htrivial l)

#print axioms exists_inversionMultiplier_aux
#print axioms inversionMultiplier_eq_char_and_fixedLineAction_iff_aux

end HodgeLean.Foundations.Library.Families.SymmetricFlatLine
