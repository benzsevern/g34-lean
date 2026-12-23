module

public import HodgeLean.Foundations.Program.G34Native.Assembly.G34PaperHmwcContinuityDefs
import HodgeLean.Foundations.Program.G34Native.Assembly.G34PaperHmwcContinuitySteps
import HodgeLean.Foundations.Program.G34Native.Assembly.G34PaperModuliU4cPointed
import HodgeLean.Foundations.Program.SchoenProjectiveBaseIso

/-! # Multiplication under the pointed HMWC fibre comparisons -/

@[expose] public noncomputable section

open AlgebraicGeometry AlgebraicGeometry.ComplexPoint CategoryTheory
open GoodReductionJacobian NeronModelInfra TopologicalSpace
open HodgeLean.Adapters HodgeLean.Foundations HodgeLean.Foundations.Program HodgeLean.Papers
open scoped CategoryTheory.MonObj

namespace HodgeLean.Foundations.Program.G34Native.G34PaperHmwcPointedCoverMultiplicationProofs

open G34PaperHmwc G34PaperHmwcContinuity BoundaryPeriodTorus

local notation "B" => wtr_Domain 4
local notation "CSpec" => Spec (CommRingCat.of ℂ)
local notation "F" => boundary_g34_universalFamily

private theorem isMonHom_of_pointed_iso {X Y : Over CSpec} [GrpObj X] [GrpObj Y]
    [IsIntegral Y.left] [Smooth Y.hom] [IsProjective Y.hom] (e : X ≅ Y)
    (h : Point.map e.hom 1 = 1) : IsMonHom e.hom := by
  let e' := (Over.forget CSpec).mapIso e
  letI : IsIso e.hom.left := e'.isIso_hom
  letI : IsIso e.inv.left := e'.isIso_inv
  letI : IsIntegral X.left := IsIntegral.of_isIso e.inv.left
  letI : Smooth X.hom := by
    rw [← Over.w e.hom]
    infer_instance
  letI : IsProjective X.hom := by
    rw [← Over.w e.hom]
    exact s2_projective_precomp_iso e.hom.left Y.hom
  exact G34PaperModuliU4cPointed.isMonHom_of_pointed e.hom h

private theorem theta_origin (m : B) :
    theta m (QuotientAddGroup.mk ((filtration m).mkQ (graphQuotientLift 0))) =
      (1 : ComplexPoint ((F).univ m).X) := by
  let V := (F).univ m
  have h : graphPeriodPoint m 0 0 = (1 : ComplexPoint V.X) := by
    rw [graphPeriodPoint_eq_abelianLatticeLoop]
    change Additive.toMul (oneParameterSubgroup V.X (dim V.X.left) _ 0) = Additive.toMul 0
    exact congrArg Additive.toMul (map_zero _)
  simpa only [graphPeriodPoint, Complex.ofReal_zero, zero_smul] using h

private theorem framedIso_map_mul {n : ℕ} {hn : 3 ≤ n} (C : Cover hn) (m : B)
    (hz : FramedZeroAt m (C.obj m) (C.objIso m))
    (x y : SchemeHomOver (𝟙 CSpec) (C.obj m).f) :
    Point.map (C.objIso m).hom
      (Over.homMk ((C.obj m).L.mul (𝟙 CSpec) x y).1 ((C.obj m).L.mul (𝟙 CSpec) x y).2) =
    Point.map (C.objIso m).hom (Over.homMk x.1 x.2) *
      Point.map (C.objIso m).hom (Over.homMk y.1 y.2) := by
  let X := C.obj m
  let V := (F).univ m
  let e := C.objIso m
  letI : GrpObj (Over.mk X.f) := X.L.grpObjOverMk
  letI : IsIntegral V.X.left := V.integral
  letI : Smooth V.X.hom := V.smooth
  letI : IsProjective V.X.hom := V.projective
  have hzero : Point.map e.hom (1 : ComplexPoint (Over.mk X.f)) = 1 := by
    apply Over.OverMorphism.ext
    have hone := congrArg Subtype.val (X.L.overHomToSchemeHomOver_one (𝟙 CSpec))
    change (1 : ComplexPoint (Over.mk X.f)).left = (X.L.one (𝟙 CSpec)).1 at hone
    change (1 : ComplexPoint (Over.mk X.f)).left ≫ e.hom.left = _
    rw [hone]
    exact hz.trans (congrArg Over.Hom.left (theta_origin m))
  letI : IsMonHom e.hom := isMonHom_of_pointed_iso e hzero
  let points := overHomEquivSchemeHomOver (Over.mk (𝟙 CSpec)) X.f
  have hmul : points.symm (X.L.mul (𝟙 CSpec) x y) = points.symm x * points.symm y := by
    apply points.injective
    rw [Equiv.apply_symm_apply]
    have h := X.L.overHomToSchemeHomOver_mul (𝟙 CSpec) (points.symm x) (points.symm y)
    change points (points.symm x * points.symm y) =
      X.L.mul (𝟙 CSpec) (points (points.symm x)) (points (points.symm y)) at h
    simpa only [Equiv.apply_symm_apply] using h.symm
  change points.symm (X.L.mul (𝟙 CSpec) x y) ≫ e.hom =
    (points.symm x ≫ e.hom) * (points.symm y ≫ e.hom)
  rw [hmul, MonObj.mul_comp]

set_option maxHeartbeats 400000 in
theorem pointedCoverMultiplication : PointedCoverMultiplication := by
  intro n hn C hz
  refine ⟨?_, fun m ↦ framedIso_map_mul C m (hz m)⟩
  intro m
  let A := (b1_complexFiber C.family (C.lift m)).total
  let V := (F).univ m
  let e := C.fibreIso m
  letI : IsIntegral V.X.left := V.integral
  letI : Smooth V.X.hom := V.smooth
  letI : IsProjective V.X.hom := V.projective
  let toPt (z : ComplexPoint A) : SchemeHomOver (𝟙 CSpec) (C.obj m).f :=
    ⟨(Point.map (C.toFramed m).hom z).left, (Point.map (C.toFramed m).hom z).w⟩
  have hcomp : (C.toFramed m).hom ≫ (C.objIso m).hom = e.hom := by
    change (e.hom ≫ (C.objIso m).inv) ≫ (C.objIso m).hom = e.hom
    simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id]
  have hmap (z : ComplexPoint A) :
      Point.map e.hom z = Point.map (C.objIso m).hom (Over.homMk (toPt z).1 (toPt z).2) := by
    change z ≫ e.hom = (z ≫ (C.toFramed m).hom) ≫ (C.objIso m).hom
    rw [Category.assoc, hcomp]
  have hmul (x y : ComplexPoint A) :
      Point.map e.hom (x * y) = Point.map e.hom x * Point.map e.hom y := by
    rw [hmap (x * y), hmap x, hmap y]
    have h := coverToFramed_map_mul C m x y
    change toPt (x * y) = (C.obj m).L.mul (𝟙 CSpec) (toPt x) (toPt y) at h
    rw [h]
    exact framedIso_map_mul C m (hz m) (toPt x) (toPt y)
  have hone : Point.map e.hom (1 : ComplexPoint A) = 1 := by
    let p : ComplexPoint V.X := Point.map e.hom (1 : ComplexPoint A)
    have hid : p * p = p :=
      (hmul 1 1).symm.trans (congrArg (Point.map e.hom) (one_mul (1 : ComplexPoint A)))
    exact mul_left_cancel (a := p) (hid.trans (mul_one p).symm)
  exact isMonHom_of_pointed_iso e hone

#print axioms pointedCoverMultiplication

end HodgeLean.Foundations.Program.G34Native.G34PaperHmwcPointedCoverMultiplicationProofs
