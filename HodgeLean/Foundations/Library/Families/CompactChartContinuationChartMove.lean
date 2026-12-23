module

public import HodgeLean.Foundations.Library.Families.CompactChartContinuation

@[expose] public section

/-!
# The selected chart walk along a path in one chart

PAPER: weil-qsqrt3-v1.5.tex §8.1, lem:gm l.466-473 (the local system `R¹a_*K` of the curve family;
its transport is the topological transport of the fibres). The paper is silent on chart moves;
standard source: Hatcher, *Algebraic Topology* (2002), §1.2 (subdivision of paths) and §2.1
(functoriality of singular homology), citation not checked against the text.

The transport of the continuation built from a choice of chart walks (`selectedWalk`) along the
image of a path `δ` that stays in one compact product chart is the chart's own `H₁` transport
`chart.geometricH1Transport`: the one-step walk `chart, δ` has the same base class, so homotopy
invariance of chart walks (`chartWalk_homotopy_invariant`) identifies the two. Consumer: unit G4b
(flatness of the stalk comparison, `actualStalkSingular_flat`).
-/

noncomputable section

open HodgeLean.Foundations.Program

namespace HodgeLean.Foundations.Library.Families.CompactChartContinuation

/-- **Unit G4a, first statement.** Along a path `δ` inside a compact product chart, the integral
`H₁` map of the selected chart walk is the chart's transport. Source: Hatcher, *Algebraic Topology*
(2002), §1.2 (subdivision of paths) and §2.1 (functoriality of singular homology), citation not
checked against the text; `chartWalk_homotopy_invariant`, `fibreMove_H1_eq_chartWalkH1Transport`,
`selectedWalk_path`. -/
theorem fibreMove_selectedWalk_h1_eq_chart {B X : Type} [TopologicalSpace B]
    [TopologicalSpace X] {π : X → B}
    {G : Type} {act : ∀ b, G → {x : X // π x = b} → {x : X // π x = b}}
    (products : HasOpenProducts π) (walks : HasWalks act)
    {U : Set B} {Fm : Type} [TopologicalSpace Fm] [CompactSpace Fm]
    (chart : CompactFamilyChart π U Fm)
    {b c : U} (δ : Path b c) :
    b6m_H1Equiv (fibreMove (selectedWalk walks
        (Path.Homotopic.Quotient.mk (δ.map (f := Subtype.val) continuous_subtype_val)))) =
      chart.geometricH1Transport b c := by
  have hpath : pathClass (selectedWalk walks
      (Path.Homotopic.Quotient.mk (δ.map (f := Subtype.val) continuous_subtype_val))) =
      pathClass (CompactChartWalk.step chart δ (CompactChartWalk.nil (π := π) c.val)) := by
    rw [selectedWalk_path]
    exact (Path.Homotopic.Quotient.trans_refl _).symm
  rw [chartWalk_homotopy_invariant products _ _ hpath, fibreMove_H1_eq_chartWalkH1Transport]
  exact LinearEquiv.trans_refl (chart.geometricH1Transport b c)

end HodgeLean.Foundations.Library.Families.CompactChartContinuation
