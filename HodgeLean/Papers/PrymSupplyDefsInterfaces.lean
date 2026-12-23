module

public import HodgeLean.Papers.G32MatrixResults
public import HodgeLean.Papers.PrymFamilyCharacters
public import HodgeLean.Papers.PrymFamilyInterfaces
public import HodgeLean.Papers.WeilIsogenyInterfaces

@[expose] public section



/-! # G32 cycle-supplier definitions

The direct Proposition 4.6 premise for stage 3 of the G32 route.
-/

noncomputable section

open HodgeLean.RealDefs

namespace HodgeLean.Papers

/-- Proposition 4.6's cycle-supplier output for every fibre.
Source: G32 v0.16, Proposition 4.6, using Proposition 4.5;
Schoen, Theorem 2.0 and Corollary 3.1; Milne, Theorem 3.2. -/
def g32s_Prop46 (P : g32h_PrymFamily) : Prop :=
  ∀ s, g32t_WeilAlg (P.fiber s)

end HodgeLean.Papers
