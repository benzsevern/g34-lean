module

public import HodgeLean.Foundations.Library.Hilbert.FlatFamilySupportedFibreClass

/-! # Adapter for the flat-family fibre class: the supported fibre class

`g34_pd2_supply` is the proposition `FlatFamilyFibreClassProps.PD2FlatFamilySupportedFibreClass`,
the binder `hPD2` of `G34PDBridge.g34_hCycleLocallyConstant_of_pd`, derived from the library
statement `flatFamily_supportedFibreClass`. The proposition is already general (no
G34 object occurs in it), so the supply is the library statement itself.
Contract check: `G34PDSupplyPD2Checks`.
Implication from the PD2 library statement, which rests on PD1 and the two one-step
statements `flatFibre_imageCycle_coheight` and `normalizedClass_comparison_eq_cycleClassOnCycles`
(both with bodies in `FlatFamilySupportedFibreClassProofs`).
-/

@[expose] public section

noncomputable section

open HodgeLean.Foundations.Library.Hilbert

namespace HodgeLean.Foundations.Program.G34Native.G34PDSupply

/-- **PD2 supply.** `PD2FlatFamilySupportedFibreClass` holds: the pullback of the normalized class
of a closed subscheme flat over a smooth base to a fibre `X ≅ Z_s`, compared to sheaf cohomology, is
the restricted Hilbert class (`slotClass`) of the fibre ideal. Source: Fulton, Intersection Theory,
2nd ed. (1998), Example 10.1.10 and §19.2 (citation not checked against the text);
`HodgeLean.Foundations.Library.Hilbert.flatFamily_supportedFibreClass`
(`Library/Hilbert/FlatFamilySupportedFibreClass.lean`). -/
theorem g34_pd2_supply : FlatFamilyFibreClassProps.PD2FlatFamilySupportedFibreClass :=
  flatFamily_supportedFibreClass

end HodgeLean.Foundations.Program.G34Native.G34PDSupply

#print axioms HodgeLean.Foundations.Program.G34Native.G34PDSupply.g34_pd2_supply
