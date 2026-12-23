module
-- shake: keep-all

public import HodgeLean.Foundations.Program.G34Native.MarkedCoverCoherenceDefs
public import Mathlib.Topology.Homotopy.Lifting

@[expose] public section

noncomputable section

namespace HodgeLean.Foundations.Program.G34Native

open Set

/-- Deck transformations fix the chart parameter.
Source: The trivial group action on the parameter of a product covering. -/
def coverConfigurationTrivialParameterAction (B G : Type) [Group G] : MulAction G B where
  smul _ b := b
  one_smul _ := rfl
  mul_smul _ _ _ := rfl

example {B G : Type} [Group G] (g : G) (b : B) :
    (coverConfigurationTrivialParameterAction B G).smul g b = b := rfl

/-- The product of the parameter with the reference punctured cover, projected
to the moving configuration through the given base chart.
Source: `CoverConfigurationTrivialization.chart` and
`GaloisCurveCover.puncturedMap`. -/
def coverConfigurationModelProjection
    {B G : Type} [TopologicalSpace B] [Group G] {r : ℕ}
    {D : B → GaloisCurveCover G r} {b₀ : B}
    (T : CoverConfigurationTrivialization D b₀) :
    B × (D b₀).puncturedSurface → PuncturedCoverConfiguration D :=
  fun p ↦ T.chart (p.1, (D b₀).puncturedMap p.2)

example {B G : Type} [TopologicalSpace B] [Group G] {r : ℕ}
    {D : B → GaloisCurveCover G r} {b₀ : B}
    (T : CoverConfigurationTrivialization D b₀)
    (b : B) (z : (D b₀).puncturedSurface) :
    (coverConfigurationModelProjection T (b, z)).val.1 = b :=
  congrArg (fun y : PuncturedCoverConfiguration D ↦ y.val.1)
    (T.chart_fibre b ((D b₀).puncturedMap z))

end HodgeLean.Foundations.Program.G34Native
