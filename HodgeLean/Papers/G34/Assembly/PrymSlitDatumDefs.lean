module

public import HodgeLean.Foundations.Program.G34Native.MarkedFullBasePrymTransport
public import HodgeLean.Foundations.Program.G34Native.PrintedCommonWindowWalks
public import HodgeLean.Foundations.Program.G34Native.MarkedFullBaseGlobalTopologyChecks
public import HodgeLean.Foundations.Program.G34Native.MarkedCompactFibreMonodromy

@[expose] public section

/-!
# The integral dual lattice of the Prym periods (Leray chain D, unit F′1): definitions

`integralDualLattice b` is the lattice of integral characters of the full-base Prym period fibre
at `b`: the rational characters taking integer values on every period. It is defined by its
membership clause, without any choice, so that the slit datum of unit F′2 can carry it as its
`lattice` field.

Assembly instrument: definitions only.
-/

noncomputable section

open HodgeLean.Foundations.Program HodgeLean.Papers HodgeLean.RealDefs HodgeLean.Adapters
open HodgeLean.Foundations.Program.G34Native

namespace HodgeLean.Papers.G34.G34PrymSlitDatum

local notation "hcoverActual" => MarkedFullBaseGlobalSheet.global_projection_isCoveringMap
local notation "hmonoActual" => MarkedCompactTotal.printed_fibre_monodromy_agreement_actual
local notation "walksActual" => printedCommonWindow_hasWalks hcoverActual hmonoActual
local notation "ActualPeriods" =>
  MarkedFullBasePrymTransport.periods hcoverActual hmonoActual walksActual

set_option maxHeartbeats 400000 in
/-- The integral characters of the Prym period fibre at `b`, as an additive subgroup of the rational
dual. Source: G34 v1.5, §3.2 Lemma 3.3 and §8.1 Lemma 8.2 (checked against source): the integral
structure of the rational cohomology of the Prym fibre is the dual of its period lattice;
Birkenhake–Lange, Complex Abelian Varieties, 2nd ed. (2004), §1.1 (citation not checked against the
text). -/
def integralDualSubgroup (b : boundary_punctured 17) :
    AddSubgroup (b2b_dual ((ActualPeriods).fiber b)) where
  carrier := {x | ∀ l, ∃ m : ℤ, x l = (m : ℚ)}
  zero_mem' := fun _ ↦ ⟨0, by rw [LinearMap.zero_apply, Int.cast_zero]⟩
  add_mem' := by
    intro x y hx hy l
    obtain ⟨m, hm⟩ := hx l
    obtain ⟨n, hn⟩ := hy l
    exact ⟨m + n, by rw [LinearMap.add_apply, hm, hn, Int.cast_add]⟩
  neg_mem' := by
    intro x hx l
    obtain ⟨m, hm⟩ := hx l
    exact ⟨-m, by rw [LinearMap.neg_apply, hm, Int.cast_neg]⟩

set_option maxHeartbeats 400000 in
/-- The integral dual lattice of the Prym period fibre at `b`: the characters taking integer values
on every period, as a `ℤ`-submodule of the fibre of the dual local system. Source: G34 v1.5, §3.2
Lemma 3.3 and §8.1 Lemma 8.2 (checked against source): the integral structure of the rational
cohomology of the Prym fibre is the dual of its period lattice; Birkenhake–Lange, Complex Abelian
Varieties, 2nd ed. (2004), §1.1 (citation not checked against the text). -/
def integralDualLattice (b : boundary_punctured 17) :
    Submodule ℤ ((b2b_dualLocalSystem (ActualPeriods)).fiber b) :=
  (integralDualSubgroup b).toIntSubmodule

end HodgeLean.Papers.G34.G34PrymSlitDatum
