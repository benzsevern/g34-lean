module

public import HodgeLean.Foundations.Program.G34Native.PeripheralBasedHomeomorph

@[expose] public section

/-! # Composition at the retained regular base point -/

set_option maxHeartbeats 400000
noncomputable section
namespace HodgeLean.Foundations.Program.G34Native

/-- Apply the first sphere map and then the second. -/
def PeripheralBasedHomeomorph.trans {r : ℕ} {b : Fin r → OnePoint ℂ}
    {y : {z : OnePoint ℂ // z ∉ Set.range b}}
    (E F : PeripheralBasedHomeomorph b y) : PeripheralBasedHomeomorph b y where
  sphere := E.sphere.trans F.sphere
  branch i := by change F.sphere (E.sphere (b i)) = b i; rw [E.branch, F.branch]
  base := by change F.sphere (E.sphere y) = y; rw [E.base, F.base]

/-- Composition retains the order of the actual based group maps. -/
theorem PeripheralBasedHomeomorph.trans_induced {r : ℕ} {b : Fin r → OnePoint ℂ}
    {y : {z : OnePoint ℂ // z ∉ Set.range b}}
    (E F : PeripheralBasedHomeomorph b y) :
    (E.trans F).induced = F.induced.comp E.induced := by
  ext p
  rw [MonoidHom.comp_apply]
  simp only [PeripheralBasedHomeomorph.induced, FundamentalGroup.mapOfEq_apply]
  rw [Path.Homotopic.Quotient.map_cast]
  obtain ⟨a, ha⟩ := Quotient.exists_rep p.asHom
  rw [← ha]
  rfl

#print axioms PeripheralBasedHomeomorph.trans_induced
end HodgeLean.Foundations.Program.G34Native
