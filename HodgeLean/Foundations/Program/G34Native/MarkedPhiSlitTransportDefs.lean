module
-- shake: keep-all

public import HodgeLean.Foundations.Program.G34Native.MarkedPlumbingMeridian
public import HodgeLean.Foundations.Program.G34Native.MarkedPlumbingUnipotence

@[expose] public section

noncomputable section
open CategoryTheory
open scoped BigOperators Matrix TensorProduct UpperHalfPlane
open HodgeLean.Papers HodgeLean.RealDefs HodgeLean.Adapters

namespace HodgeLean.Foundations.Program.G34Native

/-- Based plumbing positive turn after passing to labelled configurations.
Source: G34 v1.5, Lemma 8.2 and Appendix A; `marked_plumbing_positiveLoop`. -/
def markedPhiPositiveBraid (j : Fin 17) :
    FundamentalGroup _ (marked_plumbing_configuration marked_plumbing_basepoint) :=
  marked_plumbing_braid marked_plumbing_basepoint (FundamentalGroup.fromPath
    (Path.Homotopic.Quotient.mk (marked_plumbing_positiveLoop j)))

example (j : Fin 17) :
    markedPhiPositiveBraid j = marked_plumbing_braid marked_plumbing_basepoint
      (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk (marked_plumbing_positiveLoop j))) :=
  rfl

/-- The based homomorphism used to read boundary meridians in the configuration chart.
Source: `marked_plumbing_braid` and functoriality of the fundamental group. -/
def markedPhiBoundaryBraid {b₀ : boundary_punctured 17}
    (f : C(boundary_punctured 17, {q : marked_plumbing_neighborhood // ∀ j, q.val j ≠ 0}))
    (hbase : f b₀ = marked_plumbing_basepoint) :
    FundamentalGroup (boundary_punctured 17) b₀ →*
      FundamentalGroup _ (marked_plumbing_configuration marked_plumbing_basepoint) :=
  (marked_plumbing_braid marked_plumbing_basepoint).comp (FundamentalGroup.mapOfEq f hbase)

example {b₀ : boundary_punctured 17}
    (f : C(boundary_punctured 17, {q : marked_plumbing_neighborhood // ∀ j, q.val j ≠ 0}))
    (hbase : f b₀ = marked_plumbing_basepoint) :
    markedPhiBoundaryBraid f hbase 1 = 1 :=
  map_one _

end HodgeLean.Foundations.Program.G34Native
