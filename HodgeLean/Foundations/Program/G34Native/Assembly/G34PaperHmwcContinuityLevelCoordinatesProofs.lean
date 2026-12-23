module

public import HodgeLean.Foundations.Program.G34Native.Assembly.G34PaperHmwcContinuityDefs
import HodgeLean.Foundations.Program.G34Native.Assembly.G34PaperHmwcContinuitySteps
import HodgeLean.Foundations.AbelianQuotient.IntegralInverse

/-! # Local constancy of the marked HMWC level coordinates -/

open AlgebraicGeometry AlgebraicGeometry.ComplexPoint CategoryTheory CategoryTheory.Limits
open GoodReductionJacobian NeronModelInfra TopologicalSpace
open HodgeLean.Papers HodgeLean.Foundations.Program HodgeLean.Foundations.Analytic
open HodgeLean.Foundations.Library.Families
open scoped CategoryTheory.MonObj

namespace HodgeLean.Foundations.Program.G34Native.G34PaperHmwcContinuityLevelCoordinatesProofs

open G34PaperHmwcContinuity

local notation "B" => wtr_Domain 4
local notation "CSpec" => Spec (CommRingCat.of ℂ)
local notation "origin" => (Subtype.mk 0 (wtr_zero_mem 4) : B)

private noncomputable abbrev originVariety : wtr_Variety 4 :=
  boundary_g34_universalFamily.univ origin

local notation "X₀" => g32t_Sixfold.X originVariety

variable {n : ℕ} {hn : 3 ≤ n}

set_option maxHeartbeats 400000 in
private theorem continuous_levelCoordinate_on_chart {C : Cover hn} {U : Opens B}
    (D : AffineFamily C U) (P : MarkedProduct C) (i : Fin (2 * 8)) :
    Continuous (fun w : U ↦ (P.mark.fibre w.val).symm (C.levelPoint w.val i)) := by
  let j : Over.mk D.s ⟶ Over.mk (C.family.total.hom ≫ C.base.hom) :=
    Over.homMk ((D.X.P i).1 ≫ D.total) (by
      change ((D.X.P i).1 ≫ D.total) ≫ (C.family.total.hom ≫ C.base.hom) = D.s
      calc
        _ = ((D.X.P i).1 ≫ (D.total ≫ C.family.total.hom)) ≫ C.base.hom := by
          simp only [Category.assoc]
        _ = ((D.X.P i).1 ≫ D.X.f) ≫ (D.chart.left ≫ C.base.hom) := by
          rw [D.total_pullback.w]
          simp only [Category.assoc]
        _ = D.s := by
          rw [(D.X.P i).2, Category.id_comp]
          exact D.chart.w)
  let a (w : U) := Point.map j (D.q w)
  have ha (w : U) : a w = relTorus_fibreIncl C.base C.family (C.lift w.val)
      (C.levelPoint w.val i) := by
    apply Over.OverMorphism.ext
    change (D.q w).left ≫ ((D.X.P i).1 ≫ D.total) =
      (((C.obj w.val).P i).1 ≫ (C.toFramed w.val).inv.left) ≫
        pullback.fst C.family.total.hom (C.lift w.val).left
    rw [← Category.assoc, ← D.level w i, Category.assoc, D.comparison w]
    exact (Category.assoc ((C.obj w.val).P i).1 (C.toFramed w.val).inv.left
      (pullback.fst C.family.total.hom (C.lift w.val).left)).symm
  let s (w : U) :
      {x : B × ComplexPoint (Over.mk (C.family.total.hom ≫ C.base.hom)) //
        Point.map (relTorus_totalProj C.base C.family) x.2 = C.lift x.1} :=
    ⟨(w.val, a w), by
      change Point.map (relTorus_totalProj C.base C.family) (a w) = C.lift w.val
      rw [ha w]
      exact G34HModFamilyBaseChange.totalProj_fibreIncl C.base C.family (C.lift w.val)
        (C.levelPoint w.val i)⟩
  have hs : Continuous s :=
    (continuous_subtype_val.prodMk ((Point.continuous_map j).comp D.q.continuous)).subtype_mk _
  apply (continuous_snd.comp (P.mark.product.symm.continuous.comp hs)).congr
  intro w
  have he : P.mark.product (w.val, (P.mark.fibre w.val).symm (C.levelPoint w.val i)) = s w := by
    apply Subtype.ext
    rw [P.mark.on_fibre, Homeomorph.apply_symm_apply]
    exact congrArg (fun z ↦ (w.val, z)) (ha w).symm
  change (P.mark.product.symm (s w)).2 = _
  rw [← he, Homeomorph.symm_apply_apply]

set_option maxHeartbeats 400000 in
private theorem levelPoint_pow_eq_one (C : Cover hn) (m : B) (i : Fin (2 * 8)) :
    (C.levelPoint m i) ^ n = 1 := by
  let X := C.obj m
  let e := C.toFramed m
  letI : Group (SchemeHomOver (𝟙 CSpec) X.f) := X.L.pointGroup (𝟙 CSpec)
  let F : ComplexPoint (b1_complexFiber C.family (C.lift m)).total →*
      SchemeHomOver (𝟙 CSpec) X.f :=
    MonoidHom.mk' (fun x ↦ ⟨(Point.map e.hom x).left, (Point.map e.hom x).w⟩)
      (coverToFramed_map_mul C m)
  have hF : Function.Injective F := by
    intro x y h
    apply (cancel_mono e.hom).mp
    exact Over.OverMorphism.ext (congrArg Subtype.val h)
  let p : ComplexPoint (Over.mk X.f) := Over.homMk (X.P i).1 (X.P i).2
  have hp : (p ≫ e.inv) ≫ e.hom = p := by
    rw [Category.assoc, e.inv_hom_id, Category.comp_id]
  have hl : F (C.levelPoint m i) = X.P i :=
    Subtype.ext (congrArg (fun q : ComplexPoint (Over.mk X.f) ↦ q.left) hp)
  have hpow (k : ℕ) : (X.P i) ^ k = X.L.nsmul (𝟙 CSpec) k (X.P i) := by
    induction k with
    | zero => rfl
    | succ k ih =>
      rw [pow_succ, RelativeGroupLaw.nsmul_succ]
      exact congrArg (fun z ↦ z * X.P i) ih
  apply hF
  calc
    F ((C.levelPoint m i) ^ n) = F (C.levelPoint m i) ^ n := map_pow F _ _
    _ = (X.P i) ^ n := congrArg (fun z ↦ z ^ n) hl
    _ = F 1 := (hpow n).trans ((X.toPolarisedAbelianScheme.P_torsion i).trans (map_one F).symm)

set_option maxHeartbeats 400000 in
public theorem levelCoordinates : LocallyConstantLevelCoordinates := by
  intro n hn C P charts i
  let f (m : B) : ComplexPoint X₀ := (P.mark.fibre m).symm (C.levelPoint m i)
  have ht (m : B) : f m ^ n = 1 := by
    let e : ComplexPoint X₀ ≃* ComplexPoint (b1_complexFiber C.family (C.lift m)).total :=
      { (P.mark.fibre m).toEquiv with map_mul' := P.mul m }
    calc
      e.symm (C.levelPoint m i) ^ n = e.symm ((C.levelPoint m i) ^ n) := (map_pow e.symm _ _).symm
      _ = e.symm 1 := congrArg e.symm (levelPoint_pow_eq_one C m i)
      _ = 1 := map_one e.symm
  refine ⟨?_, ht⟩
  letI : T2Space (ComplexPoint X₀) := f4_t2Space X₀
  let T := {x : ComplexPoint X₀ // x ^ n = 1}
  letI : Finite T := (HodgeLean.Foundations.AbelianQuotient.abq_finite_pow_kernel X₀ n
    (by omega)).to_subtype
  letI : DiscreteTopology T := inferInstance
  apply (IsLocallyConstant.iff_eventually_eq f).2
  intro m
  obtain ⟨U, hm, ⟨D⟩⟩ := charts m
  let g (w : U) : T := ⟨f w.val, ht w.val⟩
  have hg : Continuous g := (continuous_levelCoordinate_on_chart D P i).subtype_mk _
  have hloc : IsLocallyConstant (fun w : U ↦ f w.val) :=
    ((IsLocallyConstant.iff_continuous g).2 hg).comp Subtype.val
  have hopen := U.isOpen.isOpenEmbedding_subtypeVal.map_nhds_eq (⟨m, hm⟩ : U)
  rw [← hopen]
  exact Filter.eventually_map.2 ((IsLocallyConstant.iff_eventually_eq _).1 hloc ⟨m, hm⟩)
