module

public import HodgeLean.Foundations.Program.SchoenTransferE1CoordinateAction
public import HodgeLean.Foundations.Program.SchoenTransferE1CurveRepresentation
public import HodgeLean.Foundations.Program.SchoenTransferE1Simultaneous
public import HodgeLean.Foundations.Program.G34Native.SupplierChartData
public import HodgeLean.Foundations.Program.SupplierChartDefs
public import HodgeLean.Foundations.Program.SchoenTransferE1DeckRepresentation
public import HodgeLean.Foundations.Program.SupplierTower.SchoenTransferE1CoordinateAction

@[expose] public section

/-! # Supplier-chart retype of `SchoenTransferE1DeckRepresentation`
Group-generic copies, over `S : SupplierChartData G`, of `s4_e1_deckPullbackRepresentation` from
`HodgeLean.Foundations.Program.SchoenTransferE1DeckRepresentation`, which are stated over `g32p_Supplier`. The proofs
are the originals with the supplier retyped; the originals are unchanged.
-/
noncomputable section
set_option maxHeartbeats 200000
set_option synthInstance.maxHeartbeats 200000
set_option maxRecDepth 4000

open CategoryTheory AlgebraicGeometry AlgebraicGeometry.ComplexPoint
open scoped TensorProduct
open HodgeLean.RealDefs HodgeLean.Adapters

attribute [local instance] Classical.propDecidable
namespace HodgeLean.Foundations.Program.SupplierTower

open HodgeLean.Foundations.Program

/-- Coordinate deck pullbacks form the actual rational tuple-group representation.
Source: Schoen (1988), §1, p. 5; the actual coordinate action and pullback functoriality. -/
def s4_e1_deckPullbackRepresentation
    {G : Type} [Group G] [Finite G] (S : SupplierChartData G) (Y : Over (Spec ↧ℂ))
    [IsIntegral Y.left] [Smooth Y.hom] [IsProjective Y.hom]
    (a : (S.H ⧸ S.χ.ker) → (Y ⟶ Y))
    (e : (S.H ⧸ S.χ.ker) ≃* Multiplicative (ZMod S.m))
    (ha1 : a 1 = 𝟙 Y) (hamul : ∀ u v, a (u * v) = a u ≫ a v)
    (h n : ℕ) [IsIntegral (g3_power Y h).left] [Smooth (g3_power Y h).hom]
    [IsProjective (g3_power Y h).hom] :
    Multiplicative (Fin h → ZMod S.m) →* Module.End ℚ (HQ (g3_power Y h) n) :=
  s4_e1_curvePullbackRepresentation (g3_power Y h)
    (fun v : Multiplicative (Fin h → ZMod S.m) => supplierChart_s2_action S Y a e h v.toAdd 1)
    (SupplierTower.s4_e1_deck_action_zero S Y a e ha1 h)
    (fun v w => (SupplierTower.s4_e1_deck_action_add S Y a e hamul h v.toAdd w.toAdd).symm) n

#print axioms SupplierTower.s4_e1_deckPullbackRepresentation

end HodgeLean.Foundations.Program.SupplierTower
