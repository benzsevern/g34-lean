module

public import HodgeLean.Adapters.LefschetzOneOneAlgebraicAbelianDefs
public import HodgeLean.Foundations.CupProductOfNatural

/-! # Transport of marked abelian periods proofs -/

@[expose] public noncomputable section

open AlgebraicGeometry AlgebraicGeometry.ComplexPoint CategoryTheory
open HodgeLean.Adapters HodgeLean.RealDefs HodgeLean.Foundations.CupProductOfNatural
open scoped CategoryTheory.MonObj

namespace HodgeLean.Foundations.Library.Families.AbelianPeriodStepsProofs

private theorem exists_circleZsmul_eq_of_additive (g : C(UnitAddCircle, UnitAddCircle))
    (hadd : ∀ x y, g (x + y) = g x + g y) : ∃ k : ℤ, g = circleZsmul k := by
  have hgzero : g 0 = 0 := (AddMonoidHom.mk' g hadd).map_zero
  let cover : C(ℝ, UnitAddCircle) :=
    ⟨fun r => (r : UnitAddCircle), AddCircle.continuous_mk' (1 : ℝ)⟩
  have hzero : ((0 : ℝ) : UnitAddCircle) = (g.comp cover) 0 := by
    change ((0 : ℝ) : UnitAddCircle) = g ((0 : ℝ) : UnitAddCircle)
    rw [AddCircle.coe_zero, hgzero]
  obtain ⟨F, ⟨hFzero, hF⟩, _⟩ :=
    (AddCircle.isCoveringMap_coe (1 : ℝ)).existsUnique_continuousMap_lifts (g.comp cover) 0 0 hzero
  have hFcoe (r : ℝ) : (F r : UnitAddCircle) = g (r : UnitAddCircle) := congrFun hF r
  have hFadd (x y : ℝ) : F (x + y) = F x + F y := by
    have heq : (fun r : ℝ => (r : UnitAddCircle)) ∘ (fun r => F (x + r)) =
        (fun r : ℝ => (r : UnitAddCircle)) ∘ (fun r => F x + F r) := by
      funext r
      change (F (x + r) : UnitAddCircle) = ((F x + F r : ℝ) : UnitAddCircle)
      simp only [hFcoe, AddCircle.coe_add, hadd]
    exact congrFun ((AddCircle.isCoveringMap_coe (1 : ℝ)).eq_of_comp_eq
      (F.continuous.comp (continuous_const.add continuous_id))
      (continuous_const.add F.continuous) heq 0 (by
        change F (x + 0) = F x + F 0
        rw [add_zero, hFzero, add_zero])) y
  let L := (AddMonoidHom.mk' F hFadd).toRealLinearMap F.continuous
  have hFlinear (r : ℝ) : F r = r * F 1 := by
    change L r = r • L 1
    rw [← L.map_smul, smul_eq_mul, mul_one]
  have hFone : (F 1 : UnitAddCircle) = 0 := by
    rw [hFcoe, AddCircle.coe_period, hgzero]
  obtain ⟨k, hk⟩ := (AddCircle.coe_eq_zero_iff (1 : ℝ)).mp hFone
  refine ⟨k, ContinuousMap.ext fun t => ?_⟩
  obtain ⟨r, rfl⟩ := QuotientAddGroup.mk_surjective t
  change g (r : UnitAddCircle) = k • (r : UnitAddCircle)
  rw [← hFcoe, ← AddCircle.coe_zsmul, hFlinear, ← hk]
  congr 1
  simp only [zsmul_eq_mul, mul_one, mul_comm]

private theorem abelianLatticeLoop_add
    (X : Over (Spec ↧ℂ)) [GrpObj X] [IsIntegral X.left] [Smooth X.hom]
    [IsProjective X.hom] (a : abelianPeriodLattice X) (u v : UnitAddCircle) :
    abelianLatticeLoop X a (u + v) = abelianLatticeLoop X a u * abelianLatticeLoop X a v := by
  let φ := HodgeLean.Foundations.oneParameterSubgroup X (TopologicalSpace.dim X.left)
    (a : Fin (TopologicalSpace.dim X.left) → ℂ)
  have hφ : AddSubgroup.zmultiples (1 : ℝ) ≤ φ.ker :=
    AddSubgroup.zmultiples_le_of_mem (by exact a.property)
  exact congrArg Additive.toMul ((QuotientAddGroup.lift _ φ hφ).map_add u v)

theorem map_abelianLatticeLoop_of_preservesPeriods_aux
    {X Y : Over (Spec ↧ℂ)} [GrpObj X] [GrpObj Y]
    [IsIntegral X.left] [Smooth X.hom] [IsProjective X.hom]
    [IsIntegral Y.left] [Smooth Y.hom] [IsProjective Y.hom]
    (f : ComplexPoint X →* ComplexPoint Y) (hf : Continuous f)
    (a : abelianPeriodLattice X) (b : abelianPeriodLattice Y)
    (hperiod : ∀ x : HQ Y 1,
      abelianPeriod X (sheafPullbackLinear (TopCat.ofHom ⟨f, hf⟩) 1 x) a =
        abelianPeriod Y x b) (t : UnitAddCircle) :
    f (abelianLatticeLoop X a t) = abelianLatticeLoop Y b t := by
  let e := HodgeLean.Foundations.complexPointUniformization Y (TopologicalSpace.dim Y.left)
  change Additive.ofMul (f (abelianLatticeLoop X a t)) = Additive.ofMul (abelianLatticeLoop Y b t)
  apply e.injective
  funext i
  let coord : C(ComplexPoint Y, UnitAddCircle) :=
    ⟨fun y => e (Additive.ofMul y) i,
      (continuous_apply i).comp (e.continuous.comp continuous_ofMul)⟩
  have hcoord (y z : ComplexPoint Y) : coord (y * z) = coord y + coord z :=
    congrFun (e.map_add (Additive.ofMul y) (Additive.ofMul z)) i
  let F : C(ComplexPoint X, ComplexPoint Y) := ⟨f, hf⟩
  let p := coord.comp (F.comp (abelianLatticeLoop X a))
  let q := coord.comp (abelianLatticeLoop Y b)
  obtain ⟨k, hk⟩ := exists_circleZsmul_eq_of_additive p (fun u v => by
    change coord (f (abelianLatticeLoop X a (u + v))) =
      coord (f (abelianLatticeLoop X a u)) + coord (f (abelianLatticeLoop X a v))
    rw [abelianLatticeLoop_add, map_mul, hcoord])
  obtain ⟨l, hl⟩ := exists_circleZsmul_eq_of_additive q (fun u v => by
    change coord (abelianLatticeLoop Y b (u + v)) =
      coord (abelianLatticeLoop Y b u) + coord (abelianLatticeLoop Y b v)
    rw [abelianLatticeLoop_add, hcoord])
  let circleGenerator := HodgeLean.Foundations.Singular.circleClass
  let coordinateClass :=
    AlgebraicTopology.Singular.cohomologyMap ℚ 1 (TopCat.ofHom coord) circleGenerator
  let x := (cupComparison Y 1).symm coordinateClass
  have hx : cupComparison Y 1 x = coordinateClass :=
    (cupComparison Y 1).apply_symm_apply coordinateClass
  have hdegree : loopPeriod p circleGenerator = loopPeriod q circleGenerator := by
    have h := hperiod x
    change loopPeriod (abelianLatticeLoop X a)
        (cupComparison X 1 (sheafPullbackLinear (TopCat.ofHom F) 1 x)) =
      loopPeriod (abelianLatticeLoop Y b) (cupComparison Y 1 x) at h
    rw [cupComparison_sheafPullback, hx] at h
    simpa only [p, q, loopPeriod_comp, coordinateClass] using h
  simp only [hk, hl, circleGenerator, loopPeriod_circleZsmul] at hdegree
  have hkl : k = l := Int.cast_injective hdegree
  have hpq : p = q := by rw [hk, hl, hkl]
  exact DFunLike.congr_fun hpq t

private theorem bh4_periodPair_cupWedgeEquiv_ιMulti
    (X : Over (Spec ↧ℂ)) [GrpObj X] [IsIntegral X.left] [Smooth X.hom]
    [IsProjective X.hom] (a b : abelianPeriodLattice X) (v : Fin 2 → HQ X 1) :
    bh4_periodPair X a b ((torusCohomology_cupProductOf X).cupWedgeEquiv 2
      (exteriorPower.ιMulti ℚ 2 v)) =
      abelianPeriod X (v 0) a * abelianPeriod X (v 1) b -
        abelianPeriod X (v 1) a * abelianPeriod X (v 0) b := by
  simp only [bh4_periodPair, LinearMap.coe_mk, AddHom.coe_mk,
    LinearEquiv.symm_apply_apply, exteriorPower.map_apply_ιMulti,
    HodgeLean.Foundations.Symplectic.contract_ιMulti, Function.comp_apply,
    AddMonoidHom.sub_apply, AddMonoidHom.smul_apply, smul_eq_mul, LinearEquiv.coe_coe,
    abelianPeriodEquiv, Classical.choose_spec (spec_abelianPeriod_equiv X)]

theorem bh4_periodPair_sheafPullback_of_preservesPeriods_aux
    {X Y : Over (Spec ↧ℂ)} [GrpObj X] [GrpObj Y]
    [IsIntegral X.left] [Smooth X.hom] [IsProjective X.hom]
    [IsIntegral Y.left] [Smooth Y.hom] [IsProjective Y.hom]
    (f : TopCat.of (ComplexPoint X) ⟶ TopCat.of (ComplexPoint Y))
    (a b : abelianPeriodLattice X) (a' b' : abelianPeriodLattice Y)
    (ha : ∀ x : HQ Y 1, abelianPeriod X (sheafPullbackLinear f 1 x) a =
      abelianPeriod Y x a')
    (hb : ∀ x : HQ Y 1, abelianPeriod X (sheafPullbackLinear f 1 x) b =
      abelianPeriod Y x b') (c : HQ Y 2) :
    bh4_periodPair X a b (sheafPullbackLinear f 2 c) = bh4_periodPair Y a' b' c := by
  let e := (torusCohomology_cupProductOf Y).cupWedgeEquiv 2
  have h : (bh4_periodPair X a b).comp ((sheafPullbackLinear f 2).comp e.toLinearMap) =
      (bh4_periodPair Y a' b').comp e.toLinearMap := by
    apply exteriorPower.linearMap_ext
    apply AlternatingMap.ext
    intro v
    change bh4_periodPair X a b (sheafPullbackLinear f 2 (e (exteriorPower.ιMulti ℚ 2 v))) =
      bh4_periodPair Y a' b' (e (exteriorPower.ιMulti ℚ 2 v))
    have hpull := LinearMap.congr_fun (sheafPullback_cupWedgeMap f 2)
      (exteriorPower.ιMulti ℚ 2 v)
    change sheafPullbackLinear f 2 (e (exteriorPower.ιMulti ℚ 2 v)) =
      (torusCohomology_cupProductOf X).cupWedgeEquiv 2
        (exteriorPower.map 2 (sheafPullbackLinear f 1) (exteriorPower.ιMulti ℚ 2 v)) at hpull
    rw [hpull, exteriorPower.map_apply_ιMulti, bh4_periodPair_cupWedgeEquiv_ιMulti,
      bh4_periodPair_cupWedgeEquiv_ιMulti]
    simp only [Function.comp_apply, ha, hb]
  simpa only [LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.apply_symm_apply] using
    LinearMap.congr_fun h (e.symm c)

end HodgeLean.Foundations.Library.Families.AbelianPeriodStepsProofs
