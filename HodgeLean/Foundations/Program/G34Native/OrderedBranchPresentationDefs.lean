module
-- shake: keep-all

public import HodgeLean.Foundations.Program.G34Native.BranchConfigurationChart

public import HodgeLean.Foundations.Program.G34Native.OrderedBranchPresentationData

@[expose] public section

open Set Topology

namespace HodgeLean.Foundations.Program.G34Native

/-- Map each generator using its original slot.
Source: `FundamentalGroup.map` and the forward-ordered input of
`NielsenPeripheralCoverExport.ofPresentationData`. -/
noncomputable def OrderedBranchPresentation.mappedGamma {B : Type*} [TopologicalSpace B] {r : ℕ}
    {D : B → Fin r → OnePoint ℂ} {b₀ t : B}
    (T : BranchConfigurationChart D b₀) (R : OrderedBranchPresentation (D b₀)) :
    Fin r → FundamentalGroup ↥(Set.range (D t))ᶜ (T.move t R.y) :=
  fun j ↦ FundamentalGroup.map ⟨T.move t, (T.move t).continuous⟩ R.y (R.gamma j)

example {B : Type*} [TopologicalSpace B] {r : ℕ}
    {D : B → Fin r → OnePoint ℂ} {b₀ t : B}
    (T : BranchConfigurationChart D b₀) (R : OrderedBranchPresentation (D b₀)) (j : Fin r) :
    R.mappedGamma (t := t) T j =
      FundamentalGroup.map ⟨T.move t, (T.move t).continuous⟩ R.y (R.gamma j) :=
  rfl

end HodgeLean.Foundations.Program.G34Native
