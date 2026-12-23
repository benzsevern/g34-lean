module

public import HodgeLean.Foundations.Program.G34Native.AppendixCellsClosedLiftProofs

/-!
# Closed lifts of Appendix A edge pairs

The lift of a two-arc retrace gives an integral edge cycle when its monodromy fixes
the marked sheet. The tracing circle supplies its singular class and period,
and evaluation of the tuple cocycle uses the orientation of the same edge pair.
These are implications from the explicit Appendix cells and the supplied crossed
cocycle.
-/

@[expose] public section

noncomputable section

open CategoryTheory AlgebraicTopology AlgebraicTopology.Singular
open HodgeLean.Foundations.Program
open HodgeLean.Foundations.Program.G34Native.MarkedReferenceAppendixCells
open scoped Manifold ContDiff

namespace HodgeLean.Foundations.Program.G34Native

local notation "C₀" => markedPrintedCover printedCoverBase
local notation "edgeAt" t => (Sum.inr (Sum.inl (t, 1)) :
  hg2_Edge PrintedReflectionGroup 20)
local notation "Π₀" => FundamentalGroup (GaloisCurveCover.puncturedBase C₀) appendixBasepoint
local notation "V" => (Fin 6 → ParabolicK)
local notation "T" => printedCoverParabolicTuple printedCoverBase

set_option maxHeartbeats 400000 in
/-- A base arc retrace fixing the marked sheet gives a common terminal vertex and an
integral cellular cycle on its two chosen lifts.
Source: G34 v1.5, §7, Lemma 7.2 and Figure 1 (checked against source);
`appendix_cells_arc_lift_punctured`, `hg2_tgt` and `hg2_bd1`. -/
theorem appendix_cells_closed_lift_cycle
    (A : AppendixCells) (hv : Function.Injective A.cells.vert)
    (t t' : Fin 20)
    (hfix : (C₀).puncturedMap_isQuotientCoveringMap.isCoveringMap.monodromy
      ⟦(A.base.arc t).trans (A.base.arc t').symm⟧ A.sheet = A.sheet) :
    A.cells.edge (edgeAt t) 1 = A.cells.edge (edgeAt t') 1 ∧
      ∃ z : LinearMap.ker (hg2_bd1 ℤ (C₀).root),
        z.val = Finsupp.single (edgeAt t) 1 - Finsupp.single (edgeAt t') 1 :=
  AppendixCellsClosedLiftProofs.appendix_cells_closed_lift_cycle_aux A hv t t' hfix

set_option maxHeartbeats 400000 in
/-- The oriented lifted edge cycle gives the singular class of the tracing loop and
the period of each smooth representative of that class.
Source: `hg8_H1map_two_edge_loop`, `hg8_period_two_edge_loop` and
`attachedPeriodEquiv_apply`; G34 v1.5, §7, Lemma 7.2 (checked against source). -/
theorem appendix_cells_closed_lift_period
    (A : AppendixCells) (hv : Function.Injective A.cells.vert)
    (he : hg8_Cells (Subtype.val ⁻¹' hg8_skel0 A.cells : Set (hg8_skel1 A.cells))
      hg8_Iends (hg8_edge1 A.cells))
    (ht : hg8_Cells (hg8_skel1 A.cells) hg8_bd A.cells.tri)
    (t t' : Fin 20) (z : LinearMap.ker (hg2_bd1 ℤ (C₀).root))
    (hz : z.val = Finsupp.single (edgeAt t) 1 - Finsupp.single (edgeAt t') 1)
    (loop : C(UnitAddCircle, (C₀).C))
    (hloop : ∀ s : unitInterval,
      loop (((s : ℝ) / 2 : ℝ) : UnitAddCircle) = A.cells.edge (edgeAt t) s ∧
      loop (((1 + (s : ℝ)) / 2 : ℝ) : UnitAddCircle) =
        A.cells.edge (edgeAt t') (unitInterval.symm s)) :
    hg8_H1map A.cells (Submodule.Quotient.mk z) =
        ((SingularChainComplex ℤ (TopCat.of (C₀).C)).sc 1).moduleCatHomologyClass
          (HodgeLean.Adapters.loopCycle ℤ loop) ∧
      ∀ γ : b3_SmoothLoop ℂ (C₀).C,
        b6m_loopClass (C₀).C γ =
            ((SingularChainComplex ℤ (TopCat.of (C₀).C)).sc 1).moduleCatHomologyClass
              (HodgeLean.Adapters.loopCycle ℤ loop) →
          attachedPeriodEquiv C₀ A.cells hv he ht (Submodule.Quotient.mk z) =
            b3_latticePeriod ℂ (C₀).C γ :=
  AppendixCellsClosedLiftProofs.appendix_cells_closed_lift_period_aux A hv he ht t t' z hz loop hloop

set_option maxHeartbeats 400000 in
/-- Evaluate the Shapiro character on the oriented edge cycle. The path class in
Lean is written with multiplication in reverse traversal order. With the
crossed-cocycle law below, evaluation is the negative of its cocycle value
after applying the printed root functional.
Source: G34 v1.5, §7, Proposition 7.1 Step 3 and Lemma 7.2 with Figure 1
(checked against source); `hg4_shapiroZ` and `equivariantCellularCharacters_mk`. -/
theorem appendix_cells_closed_lift_shapiro
    (A : AppendixCells) (t t' : Fin 20)
    (z : LinearMap.ker (hg2_bd1 ℤ (C₀).root))
    (hz : z.val = Finsupp.single (edgeAt t) 1 - Finsupp.single (edgeAt t') 1)
    (p : pc_Z T) (ρ : Π₀ →* Multiplicative (AddAut V)) (u : Π₀ → V)
    (hu : ∀ a b, u (a * b) = u a + (ρ a).toAdd (u b))
    (hρ : ∀ i v, (ρ (appendixBaseClasses i)).toAdd v = (T i).mulVec v)
    (hp : ∀ i, u (appendixBaseClasses i) = pc_c T p.val i) :
    printedRootCharacter (C₀).root
        (printedTupleCellularEquiv printedCoverBase (C₀).root
          (markedPrintedCover_root_eq printedCoverBase) (Submodule.Quotient.mk p))
        (Submodule.Quotient.mk z) =
      -printedRootFunctional (u (FundamentalGroup.fromPath
        ⟦(A.base.arc t).trans (A.base.arc t').symm⟧)) :=
  AppendixCellsClosedLiftProofs.appendix_cells_closed_lift_shapiro_aux A t t' z hz p ρ u hu hρ hp

/-- When both arc labels agree, the cellular class is zero. -/
example (A : AppendixCells) (hv : Function.Injective A.cells.vert) (t : Fin 20)
    (hfix : (C₀).puncturedMap_isQuotientCoveringMap.isCoveringMap.monodromy
      ⟦(A.base.arc t).trans (A.base.arc t).symm⟧ A.sheet = A.sheet) :
    ∃ z : LinearMap.ker (hg2_bd1 ℤ (C₀).root), z.val = 0 := by
  obtain ⟨z, hz⟩ := (appendix_cells_closed_lift_cycle A hv t t hfix).2
  exact ⟨z, hz.trans (sub_self _)⟩

#print axioms appendix_cells_closed_lift_cycle
#print axioms appendix_cells_closed_lift_period
#print axioms appendix_cells_closed_lift_shapiro

end HodgeLean.Foundations.Program.G34Native
