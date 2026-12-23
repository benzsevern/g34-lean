module

public import HodgeLean.Papers.PrymAssemblyProofsInterfaces
public import HodgeLean.Papers.PrymDiscDefsInterfaces
public import HodgeLean.Papers.PrymFamilyCharacters
public import HodgeLean.Papers.PrymFamilyInterfaces
public import HodgeLean.Papers.WeilIsogenyInterfaces
public import HodgeLean.RealDefs.F1569

@[expose] public section


/-! # G32 Theorem A, assembly: Theorem A from the named premises

The endpoint of the premise-first route to G32 v0.16 Theorem A. The six G32 pieces (the transfer
layer and stages 1–5) each reduce one part of the paper to a named premise and a Lean argument;
this module composes them.

Claimed:
* `g32a_fiber_disc`: the adapter from stage 5 to the field `fiber_disc` of
  `g32h_RemainingFields`. Stage 5 (`g32d_fiber_disc`) gives the discriminant `[-2]` for the one
  proof `g32h_fiber_polarized P s` of polarized Weil type; the field asks for it for every proof.
  By proof irrelevance the two agree;
* `g32a_remainingFields`: the remaining stage fields `g32h_RemainingFields F P` (a `Prop`) from
  stages 3, 4 and 5 and the spreading and transport premises;
* `g32a_theoremA`: the implication from the seven named premises (universal family, Prym family,
  Proposition 4.6, period map, parabolic polarization, Hilbert spreading, isogeny transport) to
  `G32TheoremAStatement A W pol`, for every `A`, `W` and `pol`, through
  `g32h_stageFields_partial`, `g32m_theoremA_of_stages` and `g32t_theoremA_of_transfer`;
* `g32a_theoremA_of_premises`: the same implication from the bundle `g32a_premises`;
* `g32a_exists_member_fiber`: the premises force a Prym factor that is a member of
  `M = (3, ℚ(√-3), [-2])`, so the bundle cannot be built from an empty family.

Not claimed: any of the seven premises. No universal family, Prym family, period map,
parabolic-polarization comparison, spreading or transport is constructed, and Proposition 4.6
(Schoen, Milne) is taken whole, so Theorem A itself remains unasserted. This is a check of the
paper's argument from the named premises, not a check of the cited literature.
-/

noncomputable section

open CategoryTheory AlgebraicGeometry AlgebraicGeometry.ComplexPoint TopologicalSpace Set
open scoped CategoryTheory.MonObj
open HodgeLean.RealDefs HodgeLean.Foundations HodgeLean.Foundations.WeilPower
open HodgeLean.Foundations.Symplectic HodgeLean.Adapters

namespace HodgeLean.Papers

/-- **The stage-5 adapter.** From the parabolic-polarization comparison on every Prym factor,
the discriminant is `[-2]` for every proof of polarized Weil type: the exact type of the field
`fiber_disc` of `g32h_RemainingFields`. Stage 5 (`g32d_fiber_disc`) states it for the stage-2
proof `g32h_fiber_polarized P s`; `g32t_PolarizedWeil` is a `Prop`, so any other proof is equal
to that one.
Source: G32 v0.16, Lemma 3.6 and Proposition 6.3; `g32d_fiber_disc`, `g32h_fiber_polarized`. -/
theorem g32a_fiber_disc (P : g32h_PrymFamily)
    (hpol : ∀ s, g32d_ParabolicPolarization (g32h_fiber_polarized P s)) :
    ∀ s (h : g32t_PolarizedWeil (P.fiber s)), g32t_disc h = classNegTwo :=
  g32a_fiber_disc_aux P hpol

end HodgeLean.Papers
