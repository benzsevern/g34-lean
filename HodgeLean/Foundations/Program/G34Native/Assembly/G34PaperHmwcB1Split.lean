module

public import HodgeLean.Foundations.Program.G34Native.Assembly.G34PaperHmwcB1SplitProofs

/-! # Three chart steps for B1

Implication from one affine chart, a normalized marked product and graph transport to the two
premises of the B1 chart comparison `transported_pairings_agree_at_chart_points`: one rational
degree-two class on the chart total space with the actual transported fibre restrictions, and
continuity of the chart marked tori in the chart point. The tori are reached through the
transported reference period torus and the continuity of the marked product in the chart.
Nothing here asserts the existence of a cover, a chart or a marked product. -/

public section

open AlgebraicGeometry AlgebraicGeometry.ComplexPoint AlgebraicTopology.Singular CategoryTheory
open GoodReductionJacobian TopologicalSpace
open HodgeLean.Adapters HodgeLean.Papers HodgeLean.RealDefs HodgeLean.Foundations
open HodgeLean.Foundations.Program HodgeLean.Foundations.Analytic
open HodgeLean.Foundations.LefschetzOneOne HodgeLean.Foundations.LefschetzOneOne.StageTwo

namespace HodgeLean.Foundations.Program.G34Native.G34PaperHmwcContinuity.B1Split

open BoundaryPeriodTorus B1B4

local notation "F" => boundary_g34_universalFamily
local notation "B" => wtr_Domain 4
local notation "Λ" => weil_period_Lattice (Fin 4 ⊕ Fin 4)
local notation "origin" => (Subtype.mk 0 (wtr_zero_mem 4) : B)

/-- B1.a. One rational degree-two class on the total space of an affine chart restricts to the
singular Chern class of the actual transported line at every chart point. The class is the pullback
of the class that `exists_rationalChernClass_on_compact_pullback` gives for `O(1)` on `P^N(ℂ)`,
along the frame map of the chart. Source: G34 v1.5, §2.1 `subsec:moduli`, TeX lines 149–150, and §6,
proof of `lem:locus`, TeX line 359 (checked against source); Voisin, *Hodge Theory and Complex
Algebraic Geometry I* (2002), §7.1.3 (citation not checked against the text), for the Chern class of
a pulled back line. -/
theorem exists_chartChernClass {n : ℕ} {hn : 3 ≤ n} {C : Cover hn} {U : Opens B}
    (D : AffineFamily C U) :
    ∃ c : Cohomology ℚ (TopCat.of (ComplexPoint (Over.mk (D.X.f ≫ D.s)))) 2,
      ∀ w : U, cohomologyMap ℚ 2 (TopCat.ofHom
        ⟨Point.map (chartGraphFibre D w), Point.continuous_map (chartGraphFibre D w)⟩) c =
          transportedFibreChernClass C w.val :=
  B1SplitProofs.exists_chartChernClass_aux D

/-- One chart class supplies both restriction premises of the chart comparison. -/
example {n : ℕ} {hn : 3 ≤ n} {C : Cover hn} {U : Opens B} (D : AffineFamily C U) (w w' : U) :
    ∃ c : Cohomology ℚ (TopCat.of (ComplexPoint (Over.mk (D.X.f ≫ D.s)))) 2,
      cohomologyMap ℚ 2 (TopCat.ofHom
        ⟨Point.map (chartGraphFibre D w), Point.continuous_map (chartGraphFibre D w)⟩) c =
          transportedFibreChernClass C w.val ∧
      cohomologyMap ℚ 2 (TopCat.ofHom
        ⟨Point.map (chartGraphFibre D w'), Point.continuous_map (chartGraphFibre D w')⟩) c =
          transportedFibreChernClass C w'.val := by
  obtain ⟨c, hc⟩ := exists_chartChernClass D
  exact ⟨c, hc w, hc w'⟩

/-- B1.b. The pointed fibre comparison carries the marked reference period torus to the graph period
torus of the same two lattice vectors. Source: G34 v1.5, §6, proof of `thm:transfer`, TeX lines
369–371 (checked against source); Birkenhake–Lange, *Complex Abelian Varieties*, 2nd ed. (2004),
§1.2 (citation not checked against the text), for a pointed morphism of abelian varieties being a
homomorphism. -/
theorem fibreIso_markedPeriodTorus {n : ℕ} {hn : 3 ≤ n} {C : Cover hn}
    (P : MarkedProduct C) (hT : GraphTransport C P) (m : B) (l v : Λ)
    (t : UnitAddTorus (Fin 2)) :
    let X₀ := ((F).univ origin).X
    let marking₀ := weilPeriodIntegralMarking 3 1 (by norm_num) (F).univ
      boundary_g34_universalFamily_fibres origin
    let X := ((F).univ m).X
    let marking := weilPeriodIntegralMarking 3 1 (by norm_num) (F).univ
      boundary_g34_universalFamily_fibres m
    Point.map (C.fibreIso m).hom
        (P.mark.fibre m (bh8_periodTorus X₀ (marking₀ l) (marking₀ v) 0 t)) =
      bh8_periodTorus X (marking l) (marking v) 0 t :=
  B1SplitProofs.fibreIso_markedPeriodTorus_aux P hT m l v t

/-- B1.c. The marked product followed by the chart fibre inclusions is jointly continuous in
the chart point and the reference fibre point.
Source: G34 v1.5, §6, proof of `thm:transfer`, TeX line 369 (checked against source), for the
analytic family over a small polydisc. -/
theorem continuous_chartMarkedProduct {n : ℕ} {hn : 3 ≤ n} {C : Cover hn}
    (P : MarkedProduct C) {U : Opens B} (D : AffineFamily C U) :
    Continuous (fun p : U × ComplexPoint ((F).univ origin).X ↦
      Point.map (chartGraphFibre D p.1)
        (Point.map (C.fibreIso p.1.val).hom (P.mark.fibre p.1.val p.2))) :=
  B1SplitProofs.continuous_chartMarkedProduct_aux P D

#print axioms exists_chartChernClass
#print axioms fibreIso_markedPeriodTorus
#print axioms continuous_chartMarkedProduct

end HodgeLean.Foundations.Program.G34Native.G34PaperHmwcContinuity.B1Split
