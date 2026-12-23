module

public import HodgeLean.Foundations.Program.G34Native.Assembly.G34PaperModuliU4cLocusReduction
public import HodgeLean.Foundations.CupProductOfNatural
import HodgeLean.Foundations.AlgebraicTopology.CircleMapWinding
import HodgeLean.Foundations.Program.G34Native.Assembly.G34PaperModuliU4cPointed

/-! # Integral and holomorphic pullbacks for U4c-2
-/

@[expose] public section

noncomputable section

open AlgebraicGeometry AlgebraicGeometry.ComplexPoint CategoryTheory TopologicalSpace
open AlgebraicTopology.Singular
open HodgeLean.Adapters HodgeLean.RealDefs HodgeLean.Foundations HodgeLean.Foundations.Singular
open HodgeLean.Foundations.CupProductOfNatural
open HodgeLean.Topology.RationalSheafComparison (sheafPullback_comp sheafPullback_id)
open scoped CategoryTheory.MonObj TensorProduct

namespace HodgeLean.Foundations.Program.G34Native.G34PaperModuliU4cLocusLattice

open G34PaperModuliU4cLocusReduction CircleMapWinding
open HodgeLean.Foundations.AnalyticAlbanese.Realization (periodEquiv_apply)

private theorem circle_homotopic_zsmul (p : C(UnitAddCircle, UnitAddCircle)) :
    ∃ n : ℤ, p.Homotopic (circleZsmul n) := by
  let param : C(UnitAddCircle, Circle) := ⟨periodOne, periodOne.continuous⟩
  let unparam : C(Circle, UnitAddCircle) := ⟨periodOne.symm, periodOne.symm.continuous⟩
  let inc : C(Circle, {z : ℂ // z ≠ 0}) :=
    ⟨fun z ↦ ⟨z.val, Circle.coe_ne_zero z⟩, continuous_subtype_val.subtype_mk _⟩
  let f := inc.comp (param.comp (p.comp unparam))
  let g := unparam.comp radial
  let n := wind f
  have unit_radial (z : Circle) : radial (inc z) = z := by
    apply Subtype.ext
    change (z : ℂ) / (‖(z : ℂ)‖ : ℂ) = z
    rw [Circle.norm_coe, Complex.ofReal_one, div_one]
  have h₁ : g.comp (f.comp param) = p := by
    ext z
    change periodOne.symm (radial (inc (periodOne (p (periodOne.symm (periodOne z)))))) = p z
    rw [periodOne.symm_apply_apply, unit_radial, periodOne.symm_apply_apply]
  have h₂ : g.comp ((powerMap n).comp param) = circleZsmul n := by
    ext z
    apply periodOne.injective
    change periodOne (periodOne.symm (radial (inc (periodOne z ^ n)))) = periodOne (n • z)
    rw [periodOne.apply_symm_apply, unit_radial]
    simp only [periodOne, AddCircle.homeomorphCircle_apply, AddCircle.toCircle_zsmul]
  have h := (homotopic_iff_wind_eq f (powerMap n)).mpr (wind_powerMap n).symm
  refine ⟨n, ?_⟩
  rw [← h₁, ← h₂]
  exact (ContinuousMap.Homotopic.refl g).comp (h.comp (ContinuousMap.Homotopic.refl param))

private theorem torus_homotopic_latticeLoop {n : ℕ}
    (p : C(UnitAddCircle, UnitAddTorus (Fin n))) :
    ∃ k : Fin n → ℤ, p.Homotopic (torusLoop k) := by
  classical
  let pCoord (i : Fin n) : C(UnitAddCircle, UnitAddCircle) :=
    ⟨fun t ↦ p t i, (continuous_apply i).comp p.continuous⟩
  choose k hk using fun i ↦ circle_homotopic_zsmul (pCoord i)
  let H (i : Fin n) := Classical.choice (hk i)
  refine ⟨k, ⟨{
    toFun := fun z i ↦ H i z
    continuous_toFun := continuous_pi fun i ↦ (H i).continuous
    map_zero_left := fun z ↦ funext fun i ↦ (H i).apply_zero z
    map_one_left := fun z ↦ funext fun i ↦ (H i).apply_one z }⟩⟩

section Abelian

variable {X Y : Over (Spec ↧ℂ)} [GrpObj X] [GrpObj Y]
  [IsIntegral X.left] [Smooth X.hom] [IsProjective X.hom]
  [IsIntegral Y.left] [Smooth Y.hom] [IsProjective Y.hom]

private theorem arbitrary_loop_period (p : C(UnitAddCircle, ComplexPoint X)) (x : HQ X 1) :
    ∃ l : abelianPeriodLattice X, loopPeriod p (cupComparison X 1 x) = abelianPeriod X x l := by
  let e := complexPointTorusHomeomorph X (dim X.left)
  let t : C(ComplexPoint X, UnitAddTorus (Fin (2 * dim X.left))) := ⟨e, e.continuous⟩
  obtain ⟨k, ⟨hk⟩⟩ := torus_homotopic_latticeLoop (t.comp p)
  let b := abelianLatticeBasis X
  let l := b.equivFun.symm k
  have hl : (fun i ↦ b.repr l i) = k := b.equivFun.apply_symm_apply k
  have he : loopPeriod (t.comp p) (abelianTorusComparison X 1 x) =
      loopPeriod p (cupComparison X 1 x) := by
    rw [loopPeriod_comp]
    change loopPeriod p (cohomologyMap ℚ 1 _ (cohomologyHomeomorphEquiv e 1 _)) = _
    rw [← cohomologyHomeomorphEquiv_symm, LinearEquiv.coe_coe, LinearEquiv.symm_apply_apply,
      LinearEquiv.coe_coe]
  refine ⟨l, ?_⟩
  rw [← he, loopPeriod_eq_of_homotopy hk, abelianPeriod_eq_torusPeriod]
  change loopPeriod (torusLoop k) _ = loopPeriod (torusLoop (fun i ↦ b.repr l i)) _
  rw [hl]

private theorem preserves_periods (f : TopCat.of (ComplexPoint X) ⟶ TopCat.of (ComplexPoint Y))
    (x : HQ Y 1) (h : HasIntegralPeriods x) : HasIntegralPeriods (sheafPullbackLinear f 1 x) := by
  intro l
  rw [periodEquiv_apply]
  change ∃ z : ℤ, loopPeriod (abelianLatticeLoop X l)
    (cupComparison X 1 (sheafPullbackLinear f 1 x)) = (z : ℚ)
  rw [cupComparison_sheafPullback]
  have hmap : TopCat.ofHom f.hom = f := TopCat.ext fun _ ↦ rfl
  have heval := loopPeriod_comp f.hom (abelianLatticeLoop X l) (cupComparison Y 1 x)
  rw [hmap] at heval
  obtain ⟨w, hw⟩ := arbitrary_loop_period (f.hom.comp (abelianLatticeLoop X l)) x
  obtain ⟨z, hz⟩ := h w
  exact ⟨z, heval.symm.trans (hw.trans ((periodEquiv_apply Y x w).symm.trans hz))⟩

end Abelian

private theorem pullback_comp {A B C : Over (Spec ↧ℂ)}
    (f : TopCat.of (ComplexPoint A) ⟶ TopCat.of (ComplexPoint B))
    (g : TopCat.of (ComplexPoint B) ⟶ TopCat.of (ComplexPoint C)) :
    sheafPullbackLinear (f ≫ g) 1 =
      (sheafPullbackLinear f 1).comp (sheafPullbackLinear g 1) :=
  LinearMap.ext (sheafPullback_comp f g 1)

private theorem pullback_id (X : Over (Spec ↧ℂ)) :
    sheafPullbackLinear (X := X) (Y := X) (𝟙 _) 1 = LinearMap.id :=
  LinearMap.ext (sheafPullback_id _ 1)

/-- Constant-sheaf pullback along a homeomorphism as a rational linear equivalence.
Source: Bredon, *Sheaf Theory*, 2nd ed. (1997), §II.8, Eqs. (15)–(16) (checked against source). -/
def pullbackHomeomorph {X Y : Over (Spec ↧ℂ)} (e : ComplexPoint X ≃ₜ ComplexPoint Y) :
    HQ Y 1 ≃ₗ[ℚ] HQ X 1 :=
  let i := TopCat.isoOfHomeo e
  LinearEquiv.ofLinearMap (sheafPullbackLinear i.hom 1) (sheafPullbackLinear i.inv 1)
    (by rw [← pullback_comp, i.hom_inv_id, pullback_id])
    (by rw [← pullback_comp, i.inv_hom_id, pullback_id])

set_option maxHeartbeats 400000 in
/-- Homeomorphism pullback preserves integral degree-one periods in both directions.
Source: Birkenhake–Lange, *Complex Abelian Varieties*, 2nd ed. (2004), §1.1
(checked against source), and the classification of circle loops by winding. -/
theorem pullbackHomeomorph_integral {X Y : Over (Spec ↧ℂ)} [GrpObj X] [GrpObj Y]
    [IsIntegral X.left] [Smooth X.hom] [IsProjective X.hom]
    [IsIntegral Y.left] [Smooth Y.hom] [IsProjective Y.hom]
    (e : ComplexPoint X ≃ₜ ComplexPoint Y) (v : HQ Y 1) :
    HasIntegralPeriods v ↔ HasIntegralPeriods (pullbackHomeomorph e v) := by
  let i : TopCat.of (ComplexPoint X) ≅ TopCat.of (ComplexPoint Y) := TopCat.isoOfHomeo e
  let H : HQ Y 1 ≃ₗ[ℚ] HQ X 1 := pullbackHomeomorph e
  have hforward (x : HQ Y 1) : H x = sheafPullbackLinear (X := Y) (Y := X) i.hom 1 x := rfl
  have hbackward (x : HQ X 1) : H.symm x = sheafPullbackLinear (X := X) (Y := Y) i.inv 1 x := rfl
  change HasIntegralPeriods v ↔ HasIntegralPeriods (H v)
  constructor
  · intro hv
    rw [hforward]
    exact preserves_periods (X := X) (Y := Y) i.hom v hv
  · intro hv
    have h := preserves_periods (X := Y) (Y := X) i.inv (H v) hv
    rwa [← hbackward, H.symm_apply_apply] at h

set_option maxHeartbeats 400000 in
/-- Pullback of a composite homeomorphism is the reverse composite of pullbacks.
Source: Bredon, *Sheaf Theory*, 2nd ed. (1997), §II.8, following Eq. (15) (checked against source). -/
theorem pullbackHomeomorph_comp {A B C : Over (Spec ↧ℂ)}
    (e : ComplexPoint A ≃ₜ ComplexPoint B) (f : ComplexPoint B ≃ₜ ComplexPoint C) :
    (pullbackHomeomorph (e.trans f)).toLinearMap =
      (pullbackHomeomorph e).toLinearMap.comp (pullbackHomeomorph f).toLinearMap := by
  let u : TopCat.of (ComplexPoint A) ⟶ TopCat.of (ComplexPoint B) := (TopCat.isoOfHomeo e).hom
  let v : TopCat.of (ComplexPoint B) ⟶ TopCat.of (ComplexPoint C) := (TopCat.isoOfHomeo f).hom
  change sheafPullbackLinear (X := C) (Y := A) (u ≫ v) 1 =
    (sheafPullbackLinear (X := B) (Y := A) u 1).comp (sheafPullbackLinear (X := C) (Y := B) v 1)
  exact pullback_comp (A := A) (B := B) (C := C) u v

section Abelian

variable {X Y : Over (Spec ↧ℂ)} [GrpObj X] [GrpObj Y]
  [IsIntegral X.left] [Smooth X.hom] [IsProjective X.hom]
  [IsIntegral Y.left] [Smooth Y.hom] [IsProjective Y.hom]

omit [GrpObj X] [GrpObj Y] in
/-- The homeomorphism attached to a scheme isomorphism has its degree-one pullback.
Source: Bredon, *Sheaf Theory*, 2nd ed. (1997), §II.8, Eq. (16) (checked against source),
and `cupComparison_sheafPullback`. -/
theorem pullbackHomeomorph_iso (f : X ≅ Y) :
    (pullbackHomeomorph (Point.isoMapHomeomorph f)).toLinearMap = homPullback f.hom 1 := by
  apply LinearMap.ext
  intro x
  apply (cupComparison X 1).injective
  change cupComparison X 1 (sheafPullbackLinear (TopCat.isoOfHomeo (Point.isoMapHomeomorph f)).hom 1 x) =
    cupComparison X 1 ((cupComparison X 1).symm _)
  have hh : (TopCat.isoOfHomeo (Point.isoMapHomeomorph f)).hom =
      TopCat.ofHom (Point.continuousMap f.hom) := TopCat.ext fun _ ↦ rfl
  simp only [cupComparison_sheafPullback, LinearEquiv.apply_symm_apply, hh, LinearMap.comp_apply,
    LinearEquiv.coe_coe]

/-- A scheme morphism pulls the degree-one holomorphic summand into the holomorphic summand.
Source: Birkenhake–Lange, *Complex Abelian Varieties*, 2nd ed. (2004), Thm. 1.4.1
(checked against source), `spec_homPullback_hodge` and `translation_sheafPullback`. -/
theorem pullback_holomorphic_le (f : X ⟶ Y) :
    (complexHolomorphicH1 Y).map ((homPullback f 1).baseChange ℂ) ≤ complexHolomorphicH1 X := by
  let p := (Point.map f 1)⁻¹
  obtain ⟨e, he⟩ := G34PaperModuliU4cPointed.exists_translation Y p
  let g := f ≫ e.hom
  have hg : Point.map g 1 = 1 := by
    change Point.map (f ≫ e.hom) 1 = 1
    rw [Point.map_comp_apply, he]
    change (Point.map f 1)⁻¹ * Point.map f 1 = 1
    exact inv_mul_cancel _
  let : IsMonHom g := G34PaperModuliU4cPointed.isMonHom_of_pointed g hg
  have he' : homPullback e.hom 1 = LinearMap.id := by
    rw [← pullbackHomeomorph_iso e]
    exact LinearMap.ext (G34PaperModuliU4cPointed.translation_sheafPullback Y p e he)
  have hfg : homPullback g 1 = homPullback f 1 := by
    change homPullback (f ≫ e.hom) 1 = _
    rw [spec_homPullback_comp, he', LinearMap.comp_id]
  rw [← hfg]
  exact (spec_homPullback_hodge g).1

/-- A scheme isomorphism identifies the degree-one holomorphic summands.
Source: Birkenhake–Lange, *Complex Abelian Varieties*, 2nd ed. (2004), Thm. 1.4.1
(checked against source), and `pullback_holomorphic_le` in both directions. -/
theorem iso_pullback_holomorphic (f : X ≅ Y) :
    (complexHolomorphicH1 Y).map ((homPullback f.hom 1).baseChange ℂ) =
      complexHolomorphicH1 X := by
  have hcomp : (homPullback f.hom 1).comp (homPullback f.inv 1) = LinearMap.id := by
    rw [← spec_homPullback_comp, f.hom_inv_id, spec_homPullback_id]
  refine le_antisymm (pullback_holomorphic_le f.hom) ?_
  have h := Submodule.map_mono (f := (homPullback f.hom 1).baseChange ℂ)
    (pullback_holomorphic_le f.inv)
  rwa [← Submodule.map_comp, ← LinearMap.baseChange_comp, hcomp,
    LinearMap.baseChange_id, Submodule.map_id] at h

end Abelian

#print axioms pullbackHomeomorph
#print axioms pullback_holomorphic_le
#print axioms pullbackHomeomorph_integral
#print axioms pullbackHomeomorph_comp
#print axioms pullbackHomeomorph_iso
#print axioms iso_pullback_holomorphic

end HodgeLean.Foundations.Program.G34Native.G34PaperModuliU4cLocusLattice
