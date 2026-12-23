module

public import HodgeLean.Foundations.Program.G34Native.Assembly.G34PaperHmwcContinuityDefs
public import HodgeLean.Foundations.Library.Families.RelativeSymmetricLineDifferenceDefs
public import HodgeLean.Adapters.LefschetzOneOneAlgebraicAbelian8

/-! # Marked period maps into an affine chart of the HMWC family -/

@[expose] public noncomputable section

open AlgebraicGeometry AlgebraicGeometry.ComplexPoint AlgebraicTopology.Singular CategoryTheory
open GoodReductionJacobian TopologicalSpace
open HodgeLean.Adapters HodgeLean.Papers HodgeLean.RealDefs HodgeLean.Foundations
open HodgeLean.Foundations.Program HodgeLean.Foundations.Analytic
open HodgeLean.Foundations.Curves.Picard.LineBundles
open HodgeLean.Foundations.LefschetzOneOne HodgeLean.Foundations.LefschetzOneOne.StageTwo

namespace HodgeLean.Foundations.Program.G34Native.G34PaperHmwcContinuity.B1B4

open BoundaryPeriodTorus

local notation "F" => boundary_g34_universalFamily
local notation "B" => wtr_Domain 4
local notation "Λ" => weil_period_Lattice (Fin 4 ⊕ Fin 4)

/-- Include the marked fibre into the total space through the classified affine chart.
Source: G34 v1.5, proof of thm:transfer, TeX lines 369–371, for the local chart. -/
def chartGraphFibre {n : ℕ} {hn : 3 ≤ n} {C : Cover hn} {U : Opens B}
    (D : AffineFamily C U) (w : U) : ((F).univ w.val).X ⟶ Over.mk (D.X.f ≫ D.s) :=
  (C.objIso w.val).inv ≫ Over.homMk (D.fibre w) (by
    change D.fibre w ≫ D.X.f ≫ D.s = (C.obj w.val).f
    rw [← Category.assoc, (D.fibre_pullback w).w, Category.assoc]
    have hq : (D.q w).left ≫ D.s = 𝟙 (Spec ↧ℂ) := Over.w (D.q w)
    exact (congrArg ((C.obj w.val).f ≫ ·) hq).trans (Category.comp_id _))

/-- The ordered graph periods in a specified fibre, followed by the chart inclusion.
Source: G34 v1.5, §2.1, TeX lines 139–150, and proof of thm:transfer, lines 369–371. -/
def chartMarkedTorus {n : ℕ} {hn : 3 ≤ n} {C : Cover hn} {U : Opens B}
    (D : AffineFamily C U) (w : U) (l v : Λ) :
    C(UnitAddTorus (Fin 2), ComplexPoint (Over.mk (D.X.f ≫ D.s))) :=
  let X := ((F).univ w.val).X
  let marking := weilPeriodIntegralMarking 3 1 (by norm_num) (F).univ
    boundary_g34_universalFamily_fibres w.val
  (⟨Point.map (chartGraphFibre D w), Point.continuous_map (chartGraphFibre D w)⟩ :
    C(ComplexPoint X, ComplexPoint (Over.mk (D.X.f ≫ D.s)))).comp
    (bh8_periodTorus X (marking l) (marking v) 0)

/-- The singular rational Chern class of the actual transported line in one graph fibre.
Source: G34 v1.5, Definition 2.1, TeX lines 139–150, for the marked fibre pairing. -/
def transportedFibreChernClass {n : ℕ} {hn : 3 ≤ n} (C : Cover hn) (m : B) :
    Cohomology ℚ (TopCat.of (ComplexPoint ((F).univ m).X)) 2 :=
  let X := ((F).univ m).X
  cupComparison X 2
    (rationalChernClass X
      (framePicardMap X (analyticLineClass X
        (AnalyticPullback.analytifiedLine X (C.transportedLine m)))))

#print axioms chartGraphFibre
#print axioms chartMarkedTorus
#print axioms transportedFibreChernClass

end HodgeLean.Foundations.Program.G34Native.G34PaperHmwcContinuity.B1B4
