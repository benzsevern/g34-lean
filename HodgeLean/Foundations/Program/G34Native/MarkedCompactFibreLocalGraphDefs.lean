module
-- shake: keep-all

public import HodgeLean.Foundations.Program.G34Native.MarkedCompactFibreDefs
public import HodgeLean.Foundations.Program.G34Native.MarkedCompactTotalProofs

@[expose] public section

noncomputable section

open Set Topology HodgeLean.Foundations.Program HodgeLean.Foundations.Library.Hurwitz HodgeLean.Papers

namespace HodgeLean.Foundations.Program.G34Native.MarkedCompactTotal

open MarkedFullBaseGlobalSheet (centreCover)

local notation "B" => boundary_punctured 17

/-- A filled chart on a fixed vertical fibre.
Source: the parameter coordinate of MarkedCompactTotalProofs.baseMap_patchMap. -/
def attachedFibreDisc {b : B} (a : Patch) (u : pathComponent a.parameter)
    (hu : u.val.val = b) (z : PowerDisc.Disc) : CompactFibre b :=
  ⟨patchMap a (u, z),
    (congrArg Prod.fst (MarkedCompactTotalProofs.baseMap_patchMap a (u, z))).trans hu⟩

example {b : B} (a : Patch) (u : pathComponent a.parameter)
    (hu : u.val.val = b) (z : PowerDisc.Disc) :
    (attachedFibreDisc a u hu z).val = patchMap a (u, z) := rfl


end HodgeLean.Foundations.Program.G34Native.MarkedCompactTotal
