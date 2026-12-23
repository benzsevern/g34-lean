module

public import HodgeLean.Foundations.Program.G32MatrixMonoidFinite
public import HodgeLean.Foundations.Program.G32MatrixUnits

@[expose] public section

/-! # Finiteness of G32 from its positive integral lattice form -/

noncomputable section

namespace HodgeLean.Foundations.Program

open HodgeLean.Papers

instance HurwitzPrymRex_g32_finite : Finite g32h_G :=
  (g32MatrixMonoid_finite g32h_omega g32h_omega_sq_add).to_subtype

example : Finite g32h_G := inferInstance

end HodgeLean.Foundations.Program
