module

public import HodgeLean.Foundations.Program.G32Native.PairedC3SelectedRulingParameters
public import HodgeLean.Foundations.Program.G32Native.PairedC3AffineRatioData

@[expose] public section

/-! # The supplied data underlying the selected local ratio maps -/
noncomputable section
set_option maxHeartbeats 400000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open CategoryTheory AlgebraicGeometry
namespace HodgeLean.Foundations.Program.ResidueSelected

open HodgeLean.Foundations.Program.G32Native



open AlgebraicGeometry.RamifiedNormalization.StageFour

/-- A cover storing only the local equations and their specified maps.
There is no overlap, smoothness or marked-square assertion in these data. -/
structure PairedC3AffineRatioAtlas {X Q : Scheme} (Y : Over (Spec ↧ℂ))
    (p : Y.left ⟶ X) (i : Q ⟶ X) (D₀ D₁ : X.IdealSheafData) where
  Index : Type
  chart : Index → PairedC3AffineRatioData Y p i D₀ D₁
  covers : (⨆ j, (((D₀ ⊔ D₁) ⊔ i.ker).comap p).subschemeι ⁻¹ᵁ (chart j).V.1) = ⊤

end HodgeLean.Foundations.Program.ResidueSelected
