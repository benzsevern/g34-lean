module
-- shake: keep-all

public import HodgeLean.Foundations.Program.G34Native.PeripheralLasso

@[expose] public section

open Set Topology

namespace HodgeLean.Foundations.Program.G34Native

/-- The based input of the peripheral exporter, in forward product order.
Source: `NielsenPeripheralCoverExport.ofPresentationData`. -/
structure OrderedBranchPresentation {r : ℕ} (b : Fin r → OnePoint ℂ) where
  y : ↥(Set.range b)ᶜ
  gamma : Fin r → FundamentalGroup ↥(Set.range b)ᶜ y
  prod_eq : (List.ofFn gamma).prod = 1
  universal : ∀ (H : Type) [Group H] (v : Fin r → H), (List.ofFn v).prod = 1 →
    ∃! φ : FundamentalGroup ↥(Set.range b)ᶜ y →* H, ∀ j, φ (gamma j) = v j
  lassos : ∀ j : Fin r, PeripheralLasso (Set.range b) y (b j.rev)
  lasso_class : ∀ j, FundamentalGroup.fromPath ⟦(lassos j).loop⟧ = gamma j

example {r : ℕ} {b : Fin r → OnePoint ℂ} (R : OrderedBranchPresentation b) (j : Fin r) :
    FundamentalGroup.fromPath ⟦(R.lassos j).loop⟧ = R.gamma j :=
  R.lasso_class j

end HodgeLean.Foundations.Program.G34Native
