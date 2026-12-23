module

public import HodgeLean.Foundations.Library.ChernWhitney.LineChernFamilyProofs

/-! # Continuous families of line cores over a compact base

The first Chern class of the line given by a bundle core is locally constant in a parameter
when the base sets are jointly open and the coordinate changes are jointly continuous. The
parameter space is arbitrary; the base is compact Hausdorff. The statement makes no claim about
global constancy, about noncompact bases or about families without joint continuity.
-/

public section

open HodgeLean.Foundations.BundleResolution

namespace HodgeLean.Foundations.Library.ChernWhitney

/-- The rational first Chern class of a continuous family of rank-one bundle cores over a compact
Hausdorff base is locally constant in the parameter. Source: Atiyah, *K-Theory* (1967), §1.4, Lemma
1.4.3 (citation not checked against the text), for isomorphism of nearby members, with the method
adapted to an arbitrary parameter space; Milnor–Stasheff, *Characteristic Classes* (1974), §9,
naturality of the Euler class under bundle maps, and §14, the top Chern class as the Euler class
(citation not checked against the text), for invariance under isomorphism. -/
theorem isLocallyConstant_lineFirstChern_of_continuousCores
    {B T I : Type} [TopologicalSpace B] [TopologicalSpace T] [CompactSpace T] [T2Space T]
    (core : B → VectorBundleCore ℂ T (Fin 1 → ℂ) I)
    (hbase : ∀ i, IsOpen {p : B × T | p.2 ∈ (core p.1).baseSet i})
    (hcoord : ∀ i j, ContinuousOn (fun p : B × T ↦ (core p.1).coordChange i j p.2)
      {p : B × T | p.2 ∈ (core p.1).baseSet i ∩ (core p.1).baseSet j}) :
    IsLocallyConstant (fun b ↦ lineFirstChern (lineOfCore (core b))) :=
  isLocallyConstant_lineFirstChern_of_continuousCores_aux core hbase hcoord

#print axioms isLocallyConstant_lineFirstChern_of_continuousCores

end HodgeLean.Foundations.Library.ChernWhitney
