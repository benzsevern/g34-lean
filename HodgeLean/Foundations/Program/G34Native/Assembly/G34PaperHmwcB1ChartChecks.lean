module

public import HodgeLean.Foundations.Program.G34Native.Assembly.G34PaperHmwcB1B4Defs
public import HodgeLean.Adapters.DegreeOneLatticeLoops

/-! # The B1 Chern pairing comparison across an affine chart -/

public noncomputable section

open AlgebraicGeometry AlgebraicGeometry.ComplexPoint AlgebraicTopology.Singular CategoryTheory
open GoodReductionJacobian TopologicalSpace
open HodgeLean.Adapters HodgeLean.Papers HodgeLean.RealDefs HodgeLean.Foundations
open HodgeLean.Foundations.Program HodgeLean.Foundations.Analytic
open HodgeLean.Foundations.LefschetzOneOne HodgeLean.Foundations.LefschetzOneOne.StageTwo

namespace HodgeLean.Foundations.Program.G34Native.G34PaperHmwcContinuity.B1ChartChecks

open BoundaryPeriodTorus B1B4

local notation "F" => boundary_g34_universalFamily
local notation "B" => wtr_Domain 4
local notation "Λ" => weil_period_Lattice (Fin 4 ⊕ Fin 4)

-- The graph-fibre marking reaches the default recursion limit during conversion.
set_option maxRecDepth 4096 in
private theorem pairing_eq_chart_coefficient {n : ℕ} {hn : 3 ≤ n}
    {C : Cover hn} {U : Opens B} (D : AffineFamily C U) (w : U) (l v : Λ)
    (c : Cohomology ℚ (TopCat.of (ComplexPoint (Over.mk (D.X.f ≫ D.s)))) 2)
    (hw : cohomologyMap ℚ 2 (TopCat.ofHom
      ⟨Point.map (chartGraphFibre D w), Point.continuous_map (chartGraphFibre D w)⟩) c =
        transportedFibreChernClass C w.val) :
    graphChernPairing w.val (C.transportedLine w.val) l v =
      bh8_torusCoefficient (cohomologyMap ℚ 2 (TopCat.ofHom (chartMarkedTorus D w l v)) c) := by
  let X := ((F).univ w.val).X
  let marking := weilPeriodIntegralMarking 3 1 (by norm_num) (F).univ
    boundary_g34_universalFamily_fibres w.val
  let L := C.transportedLine w.val
  let a : HQ X 2 := rationalChernClass X
    (framePicardMap X (analyticLineClass X (AnalyticPullback.analytifiedLine X L)))
  let γ := bh8_periodTorus X (marking l) (marking v) 0
  let j : C(ComplexPoint X, ComplexPoint (Over.mk (D.X.f ≫ D.s))) :=
    ⟨Point.map (chartGraphFibre D w), Point.continuous_map (chartGraphFibre D w)⟩
  calc
    _ = bh8_torusCoefficient (cohomologyMap ℚ 2 (TopCat.ofHom γ)
          (transportedFibreChernClass C w.val)) := by
      change bh4_periodPair X (marking l) (marking v) a =
        bh8_torusCoefficient (cohomologyMap ℚ 2 (TopCat.ofHom γ) (cupComparison X 2 a))
      exact bh8_period_coefficient X (marking l) (marking v) 0 a
    _ = _ := by
      rw [← hw]
      change bh8_torusCoefficient (cohomologyMap ℚ 2 (TopCat.ofHom γ)
        (cohomologyMap ℚ 2 (TopCat.ofHom j) c)) =
        bh8_torusCoefficient (cohomologyMap ℚ 2 (TopCat.ofHom γ ≫ TopCat.ofHom j) c)
      simp only [cohomologyMap_comp, LinearMap.comp_apply]

/-- The B1 comparison on distinct chart points uses a homotopy of the two marked tori
in that chart and the restrictions of one class to the actual transported lines.
Source: Hatcher, *Algebraic Topology* (2002), Theorem 2.10 and §3.1;
G34 v1.5, §6, proof of thm:transfer, TeX lines 369–371, for the chart. -/
theorem transported_pairings_agree_at_chart_points {n : ℕ} {hn : 3 ≤ n}
    {C : Cover hn} {U : Opens B} (D : AffineFamily C U) (w w' : U) (_hne : w ≠ w')
    (c : Cohomology ℚ (TopCat.of (ComplexPoint (Over.mk (D.X.f ≫ D.s)))) 2)
    (H : ∀ l v : Λ, TopCat.Homotopy (TopCat.ofHom (chartMarkedTorus D w l v))
      (TopCat.ofHom (chartMarkedTorus D w' l v)))
    (hw : cohomologyMap ℚ 2 (TopCat.ofHom
      ⟨Point.map (chartGraphFibre D w), Point.continuous_map (chartGraphFibre D w)⟩) c =
        transportedFibreChernClass C w.val)
    (hw' : cohomologyMap ℚ 2 (TopCat.ofHom
      ⟨Point.map (chartGraphFibre D w'), Point.continuous_map (chartGraphFibre D w')⟩) c =
        transportedFibreChernClass C w'.val) :
    graphChernPairing w.val (C.transportedLine w.val) =
      graphChernPairing w'.val (C.transportedLine w'.val) := by
  funext l v
  rw [pairing_eq_chart_coefficient D w l v c hw, pairing_eq_chart_coefficient D w' l v c hw']
  exact congrArg bh8_torusCoefficient
    (DFunLike.congr_fun (HodgeLean.Adapters.cohomologyMap_eq_of_homotopy (H l v) 2) c)

#print axioms transported_pairings_agree_at_chart_points

/-- The marked fibre inclusion projects to the base point of its affine chart.
Source: G34 v1.5, §6, proof of thm:transfer, TeX lines 369–371. -/
theorem chartGraphFibre_left_comp {n : ℕ} {hn : 3 ≤ n}
    {C : Cover hn} {U : Opens B} (D : AffineFamily C U) (w : U) :
    (chartGraphFibre D w).left ≫ D.X.f =
      (C.objIso w.val).inv.left ≫ (C.obj w.val).f ≫ (D.q w).left := by
  change ((C.objIso w.val).inv.left ≫ D.fibre w) ≫ D.X.f = _
  rw [Category.assoc, (D.fibre_pullback w).w]

open scoped CategoryTheory.MonObj in
/-- The torus with two zero periods is constant at the included identity point.
Source: Birkenhake–Lange, *Complex Abelian Varieties*, 2nd ed. (2004), §1.1. -/
theorem chartMarkedTorus_zero_apply {n : ℕ} {hn : 3 ≤ n}
    {C : Cover hn} {U : Opens B} (D : AffineFamily C U) (w : U) (t : UnitAddTorus (Fin 2)) :
    chartMarkedTorus D w 0 0 t = Point.map (chartGraphFibre D w) 1 := by
  let X := ((F).univ w.val).X
  let marking := weilPeriodIntegralMarking 3 1 (by norm_num) (F).univ
    boundary_g34_universalFamily_fibres w.val
  have hloop (q : UnitAddCircle) : abelianLatticeLoop X 0 q = 1 := by
    refine Quotient.inductionOn q ?_
    intro r
    change (oneParameterSubgroup X (dim X.left) 0 r).toMul = 1
    simp only [oneParameterSubgroup_zero, AddMonoidHom.zero_apply]
    rfl
  have hexp : abelianExp X 0 = 1 := by
    change (complexExponential X (dim X.left) 0).toMul = 1
    rw [complexExponential_zero]
    rfl
  change Point.map (chartGraphFibre D w)
    (abelianExp X 0 * abelianLatticeLoop X (marking 0) (t 0) *
      abelianLatticeLoop X (marking 0) (t 1)) = _
  simp only [map_zero, hexp, hloop, mul_one]

-- The inverse comparison expands the marked graph fibre during type conversion.
set_option maxRecDepth 4096 in
/-- Recover the sheaf Chern class from its singular expression on the marked fibre.
Source: G34 v1.5, Definition 2.1, TeX lines 139–150, for the marked fibre. -/
theorem transportedFibreChernClass_sheaf_coordinates {n : ℕ} {hn : 3 ≤ n}
    (C : Cover hn) (m : B) :
    let X := ((F).univ m).X
    (cupComparison X 2).symm (transportedFibreChernClass C m) =
      rationalChernClass X
        (framePicardMap X (analyticLineClass X
          (AnalyticPullback.analytifiedLine X (C.transportedLine m)))) := by
  intro X
  let a : HQ X 2 := rationalChernClass X
    (framePicardMap X (analyticLineClass X
      (AnalyticPullback.analytifiedLine X (C.transportedLine m))))
  change (cupComparison X 2).symm (cupComparison X 2 a) = a
  exact (cupComparison X 2).symm_apply_apply a

#print axioms chartGraphFibre_left_comp
#print axioms chartMarkedTorus_zero_apply
#print axioms transportedFibreChernClass_sheaf_coordinates

end HodgeLean.Foundations.Program.G34Native.G34PaperHmwcContinuity.B1ChartChecks
