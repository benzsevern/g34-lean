module

public import HodgeLean.Foundations.Program.G34Native.Assembly.G34PaperHmwcContinuityDefs
import HodgeLean.Foundations.Program.G34Native.Assembly.G34PaperHmwcContinuitySteps
import HodgeLean.Foundations.Library.Hilbert.ComplexPointsPullback

/-! # Continuous lifts of the marked half-periods to the relative kernel -/

open AlgebraicGeometry AlgebraicGeometry.ComplexPoint CategoryTheory CategoryTheory.Limits
open GoodReductionJacobian NeronModelInfra Topology TopologicalSpace
open HodgeLean.Adapters HodgeLean.Papers HodgeLean.Foundations HodgeLean.Foundations.Program
open HodgeLean.Foundations.Library HodgeLean.Foundations.Library.Families
open scoped CategoryTheory.MonObj

namespace HodgeLean.Foundations.Program.G34Native.G34PaperHmwcContinuityContinuousMarkedHalfPeriodLiftsProofs

open G34PaperHmwcContinuity BoundaryPeriodTorus

local notation "B" => wtr_Domain 4
local notation "CSpec" => Spec (CommRingCat.of ℂ)
local notation "origin" => (Subtype.mk 0 (wtr_zero_mem 4) : B)
local notation "Λ" => weil_period_Lattice (Fin 4 ⊕ Fin 4)

private noncomputable def asComplexPoint {R : Type} [CommRing R] {Y : Scheme.{0}}
    {f : Y ⟶ Spec (CommRingCat.of R)} {t : CSpec ⟶ Spec (CommRingCat.of R)}
    (s : Spec (CommRingCat.of R) ⟶ CSpec) (ht : t ≫ s = 𝟙 CSpec)
    (x : SchemeHomOver t f) : ComplexPoint (Over.mk (f ≫ s)) :=
  Over.homMk x.1 ((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ s) x.2).trans ht))

private theorem continuous_kerLift_of_pointwise_torsion {U : Type*} [TopologicalSpace U]
    {R : Type} [CommRing R] {Y : Scheme.{0}} {f : Y ⟶ Spec (CommRingCat.of R)}
    (L : RelativeGroupLaw R f) [IsClosedImmersion (L.one (𝟙 _)).1]
    (s : Spec (CommRingCat.of R) ⟶ CSpec) (k : ℕ)
    (t : U → (CSpec ⟶ Spec (CommRingCat.of R))) (ht : ∀ u, t u ≫ s = 𝟙 CSpec)
    (x : ∀ u, SchemeHomOver (t u) f) (hx : Continuous (fun u ↦ asComplexPoint s (ht u) (x u)))
    (h : ∀ u, x u ∈ L.torsionSubset (t u) k) :
    Continuous (fun u ↦ asComplexPoint s (ht u) (RelativeGroupLawKernel.kerLift L k (x u) (h u))) := by
  let i : Over.mk (L.schemeKerStr k ≫ s) ⟶ Over.mk (f ≫ s) :=
    Over.homMk (RelativeGroupLawKernel.kerι L k)
      ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ s) (RelativeGroupLawKernel.kerι_over L k)))
  letI : IsClosedImmersion i.left :=
    inferInstanceAs (IsClosedImmersion (pullback.fst (L.schemeNsmul k) (L.one (𝟙 _)).1))
  apply (ComplexPoint.isEmbedding_map_of_closedImmersion i).continuous_iff.mpr
  convert hx using 1
  funext u
  exact Over.OverMorphism.ext (RelativeGroupLawKernel.kerLift_ι L k (x u) (h u))

private theorem continuous_point_of_pullback {U : Type*} [TopologicalSpace U]
    {V X Y S : Scheme.{0}} {a : V ⟶ X} {b : V ⟶ Y} {f : X ⟶ S} {g : Y ⟶ S}
    (h : IsPullback a b f g) (s : S ⟶ CSpec)
    (x : U → ComplexPoint (Over.mk (b ≫ g ≫ s)))
    (ha : Continuous (fun u ↦ Point.map
      (Over.homMk a ((Category.assoc _ _ _).symm.trans
        ((congrArg (· ≫ s) h.w).trans (Category.assoc _ _ _))) :
        Over.mk (b ≫ g ≫ s) ⟶ Over.mk (f ≫ s)) (x u)))
    (hb : Continuous (fun u ↦ Point.map
      (Over.homMk b rfl : Over.mk (b ≫ g ≫ s) ⟶ Over.mk (g ≫ s)) (x u))) :
    Continuous x := by
  obtain ⟨e, he⟩ := Hilbert.complexPointsPullbackHomeomorph f g s
  let i : Over.mk (b ≫ g ≫ s) ⟶ Over.mk (pullback.snd f g ≫ g ≫ s) :=
    Over.homMk h.isoPullback.hom ((Category.assoc _ _ _).symm.trans
      (congrArg (· ≫ g ≫ s) h.isoPullback_hom_snd))
  let j : Over.mk (pullback.snd f g ≫ g ≫ s) ⟶ Over.mk (b ≫ g ≫ s) :=
    Over.homMk h.isoPullback.inv ((Category.assoc _ _ _).symm.trans
      (congrArg (· ≫ g ≫ s) h.isoPullback_inv_snd))
  have hij : i ≫ j = 𝟙 _ := Over.OverMorphism.ext h.isoPullback.hom_inv_id
  have hi : IsEmbedding (Point.map i) :=
    IsEmbedding.of_leftInverse (f := Point.map j)
      (fun z ↦ show (z ≫ i) ≫ j = z by rw [Category.assoc, hij, Category.comp_id])
      (Point.continuous_map j) (Point.continuous_map i)
  apply ((IsEmbedding.subtypeVal.comp e.isEmbedding).comp hi).continuous_iff.mpr
  convert ha.prodMk hb using 1
  funext u
  change (e (Point.map i (x u))).val = _
  rw [he]
  apply Prod.ext <;> apply Over.OverMorphism.ext
  · change (x u).left ≫ i.left ≫ pullback.fst f g = (x u).left ≫ a
    rw [show i.left ≫ pullback.fst f g = a from h.isoPullback_hom_fst]
  · change (x u).left ≫ i.left ≫ pullback.snd f g = (x u).left ≫ b
    rw [show i.left ≫ pullback.snd f g = b from h.isoPullback_hom_snd]

private theorem abelianLatticeLoop_half_mul_self
    (X : Over CSpec) [GrpObj X] [IsIntegral X.left] [Smooth X.hom] [IsProjective X.hom]
    (l : abelianPeriodLattice X) :
    let u := abelianLatticeLoop X l (((2 : ℝ)⁻¹ : ℝ) : UnitAddCircle)
    u * u = 1 := by
  let φ := oneParameterSubgroup X (dim X.left) (l : Fin (dim X.left) → ℂ)
  have hφ : AddSubgroup.zmultiples (1 : ℝ) ≤ φ.ker :=
    AddSubgroup.zmultiples_le_of_mem l.2
  let ψ : UnitAddCircle →+ Additive (ComplexPoint X) := QuotientAddGroup.lift _ φ hφ
  let r : ℝ := 2⁻¹
  let a : UnitAddCircle := r
  have ha : a + a = 0 := calc
    a + a = ((r + r : ℝ) : UnitAddCircle) := (AddCircle.coe_add (1 : ℝ) r r).symm
    _ = ((1 : ℝ) : UnitAddCircle) :=
      congrArg (fun t : ℝ ↦ (t : UnitAddCircle)) (by norm_num [r])
    _ = 0 := AddCircle.coe_period (1 : ℝ)
  change Additive.toMul (ψ a + ψ a) = 1
  exact congrArg Additive.toMul (calc
    ψ a + ψ a = ψ (a + a) := (ψ.map_add a a).symm
    _ = ψ 0 := congrArg ψ ha
    _ = 0 := ψ.map_zero)

private theorem originHalfPeriod_square (l : Λ) :
    let u := graphPeriodPoint origin ((2 : ℝ)⁻¹) l
    u * u = 1 := by
  dsimp only
  rw [graphPeriodPoint_eq_abelianLatticeLoop]
  exact abelianLatticeLoop_half_mul_self _ _

variable {n : ℕ} {hn : 3 ≤ n} {C : Cover hn} {U : Opens B}

private noncomputable def chartPoint (D : AffineFamily C U) (w : U)
    (x : ComplexPoint (b1_complexFiber C.family (C.lift w.val)).total) :
    SchemeHomOver (D.q w).left D.X.f :=
  let z := Point.map (C.toFramed w.val).hom x
  ⟨z.left ≫ D.fibre w,
    (Category.assoc _ _ _).trans
      ((congrArg (z.left ≫ ·) (D.fibre_pullback w).w).trans
        ((Category.assoc _ _ _).symm.trans
          ((congrArg (· ≫ (D.q w).left) z.w).trans (Category.id_comp _))))⟩

private theorem chartPoint_mul (D : AffineFamily C U) (w : U)
    (x y : ComplexPoint (b1_complexFiber C.family (C.lift w.val)).total) :
    chartPoint D w (x * y) = D.X.L.mul (D.q w).left (chartPoint D w x) (chartPoint D w y) := by
  let pt (z : ComplexPoint (b1_complexFiber C.family (C.lift w.val)).total) :
      SchemeHomOver (𝟙 CSpec) (C.obj w.val).f :=
    ⟨(Point.map (C.toFramed w.val).hom z).left, (Point.map (C.toFramed w.val).hom z).w⟩
  have hxy : pt (x * y) = (C.obj w.val).L.mul (𝟙 CSpec) (pt x) (pt y) :=
    coverToFramed_map_mul C w.val x y
  apply Subtype.ext
  calc
    _ = (pt (x * y)).1 ≫ D.fibre w := rfl
    _ = ((C.obj w.val).L.mul (𝟙 CSpec) (pt x) (pt y)).1 ≫ D.fibre w :=
      congrArg (fun z ↦ z.1 ≫ D.fibre w) hxy
    _ = _ := by
      have restrict_mul (t : CSpec ⟶ Spec D.S) (ht : 𝟙 CSpec ≫ (D.q w).left = t) :
          ((C.obj w.val).L.mul (𝟙 CSpec) (pt x) (pt y)).1 ≫ D.fibre w =
            (D.X.L.mul t
              ⟨(chartPoint D w x).1, (chartPoint D w x).2.trans ((Category.id_comp _).symm.trans ht)⟩
              ⟨(chartPoint D w y).1, (chartPoint D w y).2.trans
                ((Category.id_comp _).symm.trans ht)⟩).1 := by
        subst t
        exact D.fibre_mul w (𝟙 CSpec) (pt x) (pt y)
      exact restrict_mul _ (Category.id_comp _)

private theorem chartPoint_torsion (D : AffineFamily C U) (P : MarkedProduct C) (l : Λ) (w : U) :
    chartPoint D w (P.mark.fibre w.val (graphPeriodPoint origin ((2 : ℝ)⁻¹) l)) ∈
      D.X.L.torsionSubset (D.q w).left 2 := by
  letI := D.X.L.pointGroup (D.q w).left
  let F : ComplexPoint (b1_complexFiber C.family (C.lift w.val)).total →*
      SchemeHomOver (D.q w).left D.X.f := MonoidHom.mk' (chartPoint D w) (chartPoint_mul D w)
  let G : ComplexPoint ((boundary_g34_universalFamily.univ origin).X) →*
      ComplexPoint (b1_complexFiber C.family (C.lift w.val)).total :=
    MonoidHom.mk' (P.mark.fibre w.val) (P.mul w.val)
  let z := graphPeriodPoint origin ((2 : ℝ)⁻¹) l
  let p : SchemeHomOver (D.q w).left D.X.f := F (G z)
  rw [RelativeGroupLaw.mem_torsionSubset, RelativeGroupLaw.isTorsionPoint_def]
  change 1 * p * p = 1
  have hz : z * z = 1 := originHalfPeriod_square l
  calc
    1 * p * p = F (G z) * F (G z) := by rw [one_mul]
    _ = F (G (z * z)) := by rw [map_mul G, map_mul F]
    _ = 1 := by rw [hz, map_one, map_one]

private theorem chartPoint_continuous (D : AffineFamily C U) (P : MarkedProduct C) (l : Λ) :
    Continuous (fun w : U ↦ asComplexPoint D.s (D.q w).w
      (chartPoint D w (P.mark.fibre w.val (graphPeriodPoint origin ((2 : ℝ)⁻¹) l)))) := by
  let z := graphPeriodPoint origin ((2 : ℝ)⁻¹) l
  let x (w : U) := asComplexPoint D.s (D.q w).w (chartPoint D w (P.mark.fibre w.val z))
  have hs : D.chart.left ≫ C.base.hom = D.s := D.chart.w
  let x' (w : U) : ComplexPoint (Over.mk (D.X.f ≫ D.chart.left ≫ C.base.hom)) :=
    Over.homMk (x w).left (by rw [hs]; exact (x w).w)
  have hc : Continuous x' := by
    apply continuous_point_of_pullback D.total_pullback C.base.hom
    · have hproduct : Continuous (fun w : U ↦ (P.mark.product (w.val, z)).val.2) :=
        continuous_snd.comp (continuous_subtype_val.comp
          (P.mark.product.continuous.comp (continuous_subtype_val.prodMk continuous_const)))
      convert hproduct using 1
      funext w
      rw [P.mark.on_fibre]
      apply Over.OverMorphism.ext
      let e := C.toFramed w.val
      let y := P.mark.fibre w.val z
      let π := pullback.fst C.family.total.hom (C.lift w.val).left
      have he : e.hom.left ≫ e.inv.left = 𝟙 _ := congrArg (fun k ↦ k.left) e.hom_inv_id
      have hcomp : D.fibre w ≫ D.total = e.inv.left ≫ π := D.comparison w
      change ((y.left ≫ e.hom.left) ≫ D.fibre w) ≫ D.total = y.left ≫ π
      calc
        _ = (y.left ≫ e.hom.left) ≫ (D.fibre w ≫ D.total) := Category.assoc _ _ _
        _ = (y.left ≫ e.hom.left) ≫ e.inv.left ≫ π :=
          congrArg ((y.left ≫ e.hom.left) ≫ ·) hcomp
        _ = y.left ≫ (e.hom.left ≫ e.inv.left) ≫ π :=
          (Category.assoc _ _ _).trans (congrArg (y.left ≫ ·) (Category.assoc _ _ _).symm)
        _ = y.left ≫ π :=
          congrArg (y.left ≫ ·) ((congrArg (· ≫ π) he).trans (Category.id_comp _))
    · let j : Over.mk D.s ⟶ Over.mk (D.chart.left ≫ C.base.hom) :=
        Over.homMk (𝟙 _) ((Category.id_comp _).trans hs)
      convert (Point.continuous_map j).comp D.q.continuous using 1
      funext w
      exact Over.OverMorphism.ext ((chartPoint D w (P.mark.fibre w.val z)).2.trans
        (Category.comp_id _).symm)
  let j : Over.mk (D.X.f ≫ D.chart.left ≫ C.base.hom) ⟶ Over.mk (D.X.f ≫ D.s) :=
    Over.homMk (𝟙 _) ((Category.id_comp _).trans (congrArg (D.X.f ≫ ·) hs.symm))
  convert (Point.continuous_map j).comp hc using 1
  funext w
  exact Over.OverMorphism.ext (Category.comp_id _).symm

private theorem chartPoint_identifies (D : AffineFamily C U) (P : MarkedProduct C)
    (hP : GraphTransport C P) (w : U) (l : Λ) :
    (chartPoint D w (P.mark.fibre w.val (graphPeriodPoint origin ((2 : ℝ)⁻¹) l))).1 =
      (graphPeriodPoint w.val ((2 : ℝ)⁻¹) l).left ≫ (C.objIso w.val).inv.left ≫ D.fibre w := by
  let y := P.mark.fibre w.val (graphPeriodPoint origin ((2 : ℝ)⁻¹) l)
  let q := graphPeriodPoint w.val ((2 : ℝ)⁻¹) l
  let i := (C.fibreIso w.val).hom.left
  let j := (C.objIso w.val).inv.left
  have h : y.left ≫ i = q.left :=
    congrArg (fun z ↦ z.left) (hP w.val ((2 : ℝ)⁻¹) l)
  change (y.left ≫ (i ≫ j)) ≫ D.fibre w = q.left ≫ j ≫ D.fibre w
  calc
    _ = ((y.left ≫ i) ≫ j) ≫ D.fibre w :=
      congrArg (· ≫ D.fibre w) (Category.assoc _ _ _).symm
    _ = (y.left ≫ i) ≫ j ≫ D.fibre w := Category.assoc _ _ _
    _ = _ := congrArg (· ≫ j ≫ D.fibre w) h

/-- The marked graph half-periods lift continuously to the multiplication-by-two kernel.
Source: G34 v1.5, proof of TeX `thm:transfer`, lines 369–371 (checked against source). -/
public theorem exists_continuousMarkedHalfPeriodLifts : ContinuousMarkedHalfPeriodLifts := by
  intro n hn C P _ hP U D E
  let A := E.family
  letI : IsProper A.X.f := A.X.bundle.proper
  letI : IsClosedImmersion (A.X.L.one (𝟙 _)).1 := by
    haveI : IsClosedImmersion ((A.X.L.one (𝟙 _)).1 ≫ A.X.f) := by
      rw [(A.X.L.one (𝟙 _)).2]
      infer_instance
    exact IsClosedImmersion.of_comp _ A.X.f
  let p (l : Λ) (w : U) := chartPoint A w (P.mark.fibre w.val (graphPeriodPoint origin ((2 : ℝ)⁻¹) l))
  let lift (l : Λ) (w : U) :=
    RelativeGroupLawKernel.kerLift A.X.L 2 (p l w) (chartPoint_torsion A P l w)
  refine ⟨{ lift := fun l ↦ ⟨fun w ↦ asComplexPoint A.s (A.q w).w (lift l w), ?_⟩
            lift_over := fun w l ↦ (lift l w).2
            identifies := fun w l ↦ (RelativeGroupLawKernel.kerLift_ι A.X.L 2
              (p l w) (chartPoint_torsion A P l w)).trans (chartPoint_identifies A P hP w l) }⟩
  exact continuous_kerLift_of_pointwise_torsion A.X.L A.s 2 (fun w ↦ (A.q w).left)
    (fun w ↦ (A.q w).w) (p l) (chartPoint_continuous A P l) (chartPoint_torsion A P l)

#print axioms exists_continuousMarkedHalfPeriodLifts

end HodgeLean.Foundations.Program.G34Native.G34PaperHmwcContinuityContinuousMarkedHalfPeriodLiftsProofs
