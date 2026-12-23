module

public import HodgeLean.Foundations.Library.ChernWhitney.PullbackBundle

@[expose] public section

/-! # Normal coordinates of the canonical bundle pullback map -/
noncomputable section
set_option maxHeartbeats 400000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open CategoryTheory AlgebraicTopology.Singular Bundle
open HodgeLean.Foundations.BundleThom HodgeLean.Foundations.BundleResolution
namespace HodgeLean.Foundations.Library.ChernWhitney

variable {B C : Type} [TopologicalSpace B] [TopologicalSpace C]
variable {k : ℕ} (F : I1ComplexBundle C k) (g : C(B, C))
variable (e : Trivialization (Fin k → ℂ)
  (TotalSpace.proj : TotalSpace (Fin k → ℂ) F.fibre → C)) [e.IsLinear ℂ]

/-- Restriction of the canonical total-space map to a pulled-back chart.
Source: Milnor–Stasheff, Characteristic Classes, §3, induced bundles. -/
def pullbackChartMap : i1_chartPair k (pullbackBundle F g).fibre (e.pullback g) ⟶
    i1_chartPair k F.fibre e :=
  TopPair.ofSubsetHom (TopCat.ofHom
    ⟨fun v => ⟨Pullback.lift (g : B → C) v.1, v.2⟩,
      ((Pullback.continuous_lift (Fin k → ℂ) F.fibre g).comp
        continuous_subtype_val).subtype_mk _⟩) (fun _ h => h)

/-- The actual pulled-back chart square commutes as a map of pairs.
Source: Milnor–Stasheff, Characteristic Classes, §3, induced bundles. -/
theorem pullbackChartMap_square :
    i1_chartInclusion k (pullbackBundle F g).fibre (e.pullback g) ≫ pullbackPairMap F g =
      pullbackChartMap F g e ≫ i1_chartInclusion k F.fibre e := rfl

/-- The canonical pullback map leaves the complex normal coordinates unchanged.
Source: Bott–Tu, Differential Forms in Algebraic Topology, §6, Thom naturality. -/
theorem pullbackChartMap_normal :
    pullbackChartMap F g e ≫ i1_chartNormal k F.fibre e =
      i1_chartNormal k (pullbackBundle F g).fibre (e.pullback g) := rfl

end HodgeLean.Foundations.Library.ChernWhitney
