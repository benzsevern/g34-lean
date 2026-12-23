module

public import HodgeLean.Foundations.Program.G34Native.Assembly.G34PaperHmwcContinuityDefs
import HodgeLean.Foundations.Program.G34Native.Assembly.G34PaperHmwcContinuitySteps
import HodgeLean.Foundations.Program.G34Native.Assembly.G34PaperModuliA2W
import HodgeLean.Foundations.Library.Families.AbelianPeriodSteps

/-! # The prescribed level coordinates in the normalized HMWC product -/

noncomputable section

open AlgebraicGeometry AlgebraicGeometry.ComplexPoint CategoryTheory
open GoodReductionJacobian NeronModelInfra
open HodgeLean.Adapters HodgeLean.RealDefs HodgeLean.Papers
open HodgeLean.Foundations.CupProductOfNatural HodgeLean.Foundations.Library.Families
open HodgeLean.Foundations.Library.Hilbert.FlatFamilyFibreClassProps (homeoHom)
open HodgeLean.Foundations.Library.Families.RelativePolarizationMarking
open scoped CategoryTheory.MonObj

namespace HodgeLean.Foundations.Program.G34Native.PrescribedLevelCoordinatesProofs

open G34PaperHmwc G34PaperHmwcContinuity G34PaperModuliA2W G34HModFamilyIso

local notation "B" => wtr_Domain 4
local notation "F" => boundary_g34_universalFamily
local notation "origin" => (Subtype.mk 0 (wtr_zero_mem 4) : B)

variable {n : ℕ} {hn : 3 ≤ n}

private theorem period_eq_of_periodEquiv_eq {X Y : Over (Spec (CommRingCat.of ℂ))}
    [GrpObj X] [IsIntegral X.left] [Smooth X.hom] [IsProjective X.hom]
    [GrpObj Y] [IsIntegral Y.left] [Smooth Y.hom] [IsProjective Y.hom]
    (f : TopCat.of (ComplexPoint X) ⟶ TopCat.of (ComplexPoint Y))
    (a : abelianPeriodLattice X) (b : abelianPeriodLattice Y) (x : HQ Y 1)
    (h : abelianPeriodEquiv X (HodgeLean.Topology.RationalSheafComparison.sheafPullback f 1 x) a =
      abelianPeriodEquiv Y x b) :
    abelianPeriod X (sheafPullbackLinear f 1 x) a = abelianPeriod Y x b := by
  rw [sheafPullbackLinear_apply]
  calc
    _ = abelianPeriodEquiv X (HodgeLean.Topology.RationalSheafComparison.sheafPullback f 1 x) a :=
      (Classical.choose_spec (spec_abelianPeriod_equiv X) _ a).symm
    _ = abelianPeriodEquiv Y x b := h
    _ = _ := Classical.choose_spec (spec_abelianPeriod_equiv Y) x b

-- The comparison at the fixed markings reached the default elaboration recursion limit.
set_option maxRecDepth 4000 in
set_option maxHeartbeats 400000 in
private theorem graphTransport_of_comparison (C : Cover hn) (P : MarkedProduct C)
    (hmul : ∀ m, IsMonHom (C.fibreIso m).hom)
    (hlc : ComparisonLocallyConstant C.base C.family C.lift C.fibreIso) :
    GraphTransport C P := by
  let start := Point.isoMapHomeomorph (C.fibreIso origin)
  let φ (m : B) := start.trans (P.mark.fibre m)
  have hφ : φ origin = Homeomorph.refl _ := by
    apply Homeomorph.ext
    intro x
    change P.mark.fibre origin (start x) = x
    rw [P.normalized, show start x = Point.map (C.fibreIso origin).hom x from
      Point.isoMapHomeomorph_apply _ _, ← Point.map_comp_apply, Iso.hom_inv_id, Point.map_id]
  have hMarked : G34FibreIsoMarked C.base C.family C.lift C.fibreIso φ := by
    refine hMarked_of_comparisonLocallyConstant C.base C.family C.lift C.fibreIso hlc φ hφ ?_
    refine ⟨(Homeomorph.prodCongr (Homeomorph.refl B) start).trans P.mark.product, ?_⟩
    intro m y
    change (P.mark.product (m, start y)).1 =
      (m, G34PDBridge.fibreIncl C.base C.family (C.lift m) (P.mark.fibre m (start y)))
    simpa only [fibreIncl_eq] using P.mark.on_fibre m (start y)
  intro m t l
  letI := hmul m
  let e := g34FibreTransport C.base C.family C.lift C.fibreIso φ m
  have he (x : ComplexPoint ((F).univ origin).X) :
      e x = Point.map (C.fibreIso m).hom (P.mark.fibre m x) := by
    have hstart : start (Point.isoMapHomeomorph (C.fibreIso origin).symm x) = x := by
      dsimp only [start]
      rw [Point.isoMapHomeomorph_apply, Point.isoMapHomeomorph_apply,
        Iso.symm_hom, ← Point.map_comp_apply, Iso.inv_hom_id, Point.map_id]
    change Point.isoMapHomeomorph (C.fibreIso m)
      (P.mark.fibre m (start (Point.isoMapHomeomorph (C.fibreIso origin).symm x))) = _
    rw [hstart, Point.isoMapHomeomorph_apply]
  have he_mul (x y : ComplexPoint ((F).univ origin).X) : e (x * y) = e x * e y := by
    rw [he, he, he, P.mul]
    exact MonObj.mul_comp _ _ _
  have he_one : e 1 = 1 := by
    have h : e 1 * e 1 = e 1 := by rw [← he_mul, one_mul]
    exact mul_left_cancel (h.trans (mul_one _).symm)
  let f : ComplexPoint ((F).univ origin).X →* ComplexPoint ((F).univ m).X :=
    { toFun := e, map_one' := he_one, map_mul' := he_mul }
  let marking := weilPeriodIntegralMarking 3 1 (by norm_num) (F).univ
    boundary_g34_universalFamily_fibres
  have hperiod (x : HQ ((F).univ m).X 1) :
      abelianPeriod ((F).univ origin).X (sheafPullbackLinear (homeoHom e) 1 x)
          (marking origin l) = abelianPeriod ((F).univ m).X x (marking m l) := by
    exact period_eq_of_periodEquiv_eq (homeoHom e) (marking origin l) (marking m l) x
      (hMarked m x l)
  rw [← he, graphPeriodPoint_eq_abelianLatticeLoop origin, graphPeriodPoint_eq_abelianLatticeLoop m]
  exact map_abelianLatticeLoop_of_preservesPeriods f e.continuous
    (marking origin l) (marking m l) hperiod (t : UnitAddCircle)

set_option maxHeartbeats 400000 in
private theorem framedLevelAt_iff_graphPoint (C : Cover hn) (m : B) (i : Fin (2 * 8)) :
    FramedLevelAt m (C.obj m) (C.objIso m) i ↔
      Point.map (C.fibreIso m).hom (C.levelPoint m i) =
        graphPeriodPoint m ((n : ℝ)⁻¹) (levelVector i) := by
  let s : ComplexPoint (Over.mk (C.obj m).f) :=
    Over.homMk ((C.obj m).P i).1 ((C.obj m).P i).2
  have hmap : Point.map (C.fibreIso m).hom (C.levelPoint m i) = Point.map (C.objIso m).hom s := by
    change Point.map (C.fibreIso m).hom (Point.map (C.toFramed m).inv s) = _
    rw [← Point.map_comp_apply]
    have hcomp : (C.toFramed m).inv ≫ (C.fibreIso m).hom = (C.objIso m).hom := by
      change ((C.objIso m).hom ≫ (C.fibreIso m).inv) ≫ (C.fibreIso m).hom = _
      rw [Category.assoc, Iso.inv_hom_id, Category.comp_id]
    rw [hcomp]
  rw [hmap]
  have hleft : FramedLevelAt m (C.obj m) (C.objIso m) i ↔
      (Point.map (C.objIso m).hom s).left = (graphPeriodPoint m ((n : ℝ)⁻¹) (levelVector i)).left := by
    unfold FramedLevelAt graphPeriodPoint
    simp only [Complex.ofReal_inv, Complex.ofReal_natCast] <;> rfl
  exact hleft.trans ⟨Over.OverMorphism.ext, congrArg Over.Hom.left⟩

/-- The normalized comparison transports the parameterized lattice loops and hence the level points.
Source: G34 v1.5, §2.1, TeX line 150 and §6, proof of Theorem `thm:transfer`, TeX lines 369–371.
-/
public theorem prescribedLevelCoordinates : PrescribedLevelCoordinates := by
  intro n hn C P hmul hlc
  have hgraph := graphTransport_of_comparison C P hmul hlc
  refine ⟨hgraph, fun m i ↦ (framedLevelAt_iff_graphPoint C m i).trans ?_⟩
  rw [← hgraph m ((n : ℝ)⁻¹) (levelVector i)]
  exact ((Point.isoMapHomeomorph (C.fibreIso m)).injective.eq_iff).trans
    (P.mark.fibre m).symm_apply_eq.symm

#print axioms prescribedLevelCoordinates

end HodgeLean.Foundations.Program.G34Native.PrescribedLevelCoordinatesProofs
