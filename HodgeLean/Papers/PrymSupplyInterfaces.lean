module

public import HodgeLean.Papers.PrymFamilyInterfaces
public import HodgeLean.Papers.PrymSupplyDefsInterfaces
public import HodgeLean.Papers.WeilIsogenyInterfaces

@[expose] public section


/-! # G32 Theorem A, stage 3: cycle suppliers

This module records the fifty-one printed admissibility checks and the direct Proposition 4.6
premise for algebraicity of the Weil classes on every fibre of a `g32h_PrymFamily`.

Claimed: the printed table has fifty-one admissible rows. Proposition 4.6 enters as a direct
premise. The geometric use of the finite certificates is not checked here. Theorem A remains
unasserted.
-/

namespace HodgeLean.Papers

/-- Proposition 4.6's cycle-supplier output for every fibre.
Source: G32 v0.16, Proposition 4.6, using Proposition 4.5;
Schoen, Theorem 2.0 and Corollary 3.1; Milne, Theorem 3.2. -/
theorem g32s_fiber_alg (P : g32h_PrymFamily) (h46 : g32s_Prop46 P) :
    ∀ s, g32t_WeilAlg (P.fiber s) :=
  h46

end HodgeLean.Papers
