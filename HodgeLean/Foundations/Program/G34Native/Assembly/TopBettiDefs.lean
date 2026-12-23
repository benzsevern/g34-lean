module
-- shake: keep-all

public import HodgeLean.Foundations.Program.G34Native.MarkedSpreadBettiDefs
public import HodgeLean.Foundations.Program.WeilClassTransport
public import HodgeLean.Foundations.Program.WeilClassTransportDefs
public import HodgeLean.Foundations.Program.LocalSystemExteriorPower
public import HodgeLean.Foundations.Program.TorusCohomologyDescent
public import HodgeLean.Foundations.Program.RelativeTorusVHS
public import HodgeLean.Foundations.Program.G34Native.BoundaryUniversalFamily

/-! # Named objects of the Betti package of the G34 top assembly

The two existential inputs of the Betti package, the degree-one comparison of
`torus_integralCharacters_flat` (with its period identity) and the eighth exterior power of the
fixed dual local system from `exteriorPower_localSystem` (with its transport identity), are
bundled in the structure `TopBetti.Ingredients`. One choice `TopBetti.ingredients` is made of the
whole structure, and the package objects are explicit definitions from it:
- `topBettiL`, the local system of the chosen ingredients;
- `topBettiDegreeOneMark m`, the inverse of the chosen degree-one comparison;
- `topBettiCohomologyMark m`, the inverse of the chosen exterior-power identification;
- `topBettiMark`, the cup–wedge marking `weilCupWedgeMarking` built from these.
The only properties of the choice are the two structure fields, stated as the characterising
lemmas `TopBetti.ingredients_periods` and `TopBetti.ingredients_transport`; the binder
properties of the named objects are derived from them in `Assembly.TopBettiProofs`. -/

@[expose] public section

noncomputable section

open AlgebraicGeometry AlgebraicGeometry.ComplexPoint CategoryTheory
open HodgeLean.Papers HodgeLean.RealDefs HodgeLean.Foundations
open HodgeLean.Adapters HodgeLean.Foundations.Singular
open HodgeLean.Foundations.Program

namespace HodgeLean.Foundations.Program.G34Native

local notation "B" => wtr_Domain 4
local notation "F" => boundary_g34_universalFamily
local notation "FixedPeriods" =>
  b2_constLocalSystem B (weil_period_Lattice (Fin 4 ⊕ Fin 4))
local macro "FixedMarkings" : term =>
  `(weilPeriodIntegralMarking 3 1 (by norm_num) (F).univ boundary_g34_universalFamily_fibres)
local notation "FixedDual" => b2b_dualLocalSystem FixedPeriods

namespace TopBetti

/-- The inputs of the Betti package: a degree-one comparison of the fixed dual local system with
first cohomology satisfying the period identity for the fixed integral period marking, and a local
system with an identification of the eighth exterior power of the fixed dual local system compatible
with transport. Source: Birkenhake–Lange, Complex Abelian Varieties, 2nd ed. (2004), §§1.1, 1.3
(citation not checked against the text); in the repository the first conjunct of
`torus_integralCharacters_flat` and `exteriorPower_localSystem`. -/
structure Ingredients where
  /-- The degree-one comparison at every fibre. -/
  compare : ∀ m, (FixedDual).fiber m ≃ₗ[ℚ] HQ ((F).univ m).X 1
  /-- The period identity of the comparison. -/
  periods : ∀ m (x : b2b_dual ((FixedPeriods).fiber m)) (l : (FixedPeriods).fiber m),
    b63g4_periodEval ((F).univ m).X (FixedMarkings m l) (compare m x) = x l
  /-- The local system carrying the eighth exterior power. -/
  L : d1_LocalSystem B
  /-- The identification of the eighth exterior power of the dual fibre with the fibre of `L`. -/
  e : ∀ m, (⋀[ℚ]^8 ((FixedDual).fiber m)) ≃ₗ[ℚ] L.fiber m
  /-- Transport along `L` is the eighth exterior power of transport of the dual system. -/
  transport : ∀ {m m'} (γ : Path.Homotopic.Quotient m m'),
    (e m).trans (L.transport γ) = (exteriorPowerEquiv ((FixedDual).transport γ) 8).trans (e m')

set_option maxRecDepth 8000 in
set_option maxHeartbeats 400000 in
/-- The inputs of the Betti package exist.
Source: `torus_integralCharacters_flat` (first conjunct, at the fixed periods and the fixed
integral period marking) and `exteriorPower_localSystem` (at the fixed dual system, `n = 8`). -/
theorem ingredients_nonempty : Nonempty Ingredients := by
  obtain ⟨compare, _, heval, _⟩ :=
    torus_integralCharacters_flat (FixedPeriods) id (fun m ↦ ((F).univ m).X) (FixedMarkings)
  obtain ⟨L, e, he⟩ := exteriorPower_localSystem (FixedDual) 8
  exact ⟨⟨compare, heval, L, e, he⟩⟩

/-- The chosen inputs of the Betti package: one choice of the whole structure, so that every
named object below is built from the same comparison and the same local system.
Source: `ingredients_nonempty`; characterised by `ingredients_periods` and
`ingredients_transport`. -/
def ingredients : Ingredients := Classical.choice ingredients_nonempty

example : Nonempty Ingredients := ⟨ingredients⟩

set_option maxHeartbeats 400000 in
/-- Characterising lemma: the chosen comparison satisfies the period identity.
Source: the field `Ingredients.periods` of `ingredients`. -/
theorem ingredients_periods (m : B) (x : b2b_dual ((FixedPeriods).fiber m))
    (l : (FixedPeriods).fiber m) :
    b63g4_periodEval ((F).univ m).X (FixedMarkings m l) (ingredients.compare m x) = x l :=
  ingredients.periods m x l

set_option maxHeartbeats 400000 in
/-- Characterising lemma: the chosen identification intertwines transport along the chosen local
system with the eighth exterior power of transport of the fixed dual system.
Source: the field `Ingredients.transport` of `ingredients`. -/
theorem ingredients_transport {m m' : B} (γ : Path.Homotopic.Quotient m m') :
    (ingredients.e m).trans (ingredients.L.transport γ) =
      (exteriorPowerEquiv ((FixedDual).transport γ) 8).trans (ingredients.e m') :=
  ingredients.transport γ

end TopBetti

/-- The local system `L` of the Betti package of the top assembly.
Source: `TopBetti.ingredients` (the local system of `exteriorPower_localSystem` at the fixed
dual system, `n = 8`). -/
def topBettiL : d1_LocalSystem B := TopBetti.ingredients.L

/-- The degree-one marking of the Betti package: the inverse of the chosen degree-one
comparison.
Source: `TopBetti.ingredients` (the comparison of `torus_integralCharacters_flat`). -/
def topBettiDegreeOneMark (m : B) : HQ ((F).univ m).X 1 ≃ₗ[ℚ] (FixedDual).fiber m :=
  (TopBetti.ingredients.compare m).symm

/-- The exterior-power marking of the Betti package: the inverse of the chosen identification
of the eighth exterior power of the dual fibre with the fibre of `topBettiL`.
Source: `TopBetti.ingredients` (the identification of `exteriorPower_localSystem`). -/
def topBettiCohomologyMark (m : B) : topBettiL.fiber m ≃ₗ[ℚ] (⋀[ℚ]^8 ((FixedDual).fiber m)) :=
  (TopBetti.ingredients.e m).symm

/-- The degree-`2 · f1_weilDegree` marking of the Betti package: the cup–wedge marking built
from the chosen comparison and the chosen exterior-power identification.
Source: `weilCupWedgeMarking` at `TopBetti.ingredients`. -/
def topBettiMark (m : B) :
    HQ ((F).univ m).X (2 * f1_weilDegree ((F).univ m)) ≃ₗ[ℚ] topBettiL.fiber m :=
  weilCupWedgeMarking (F).univ (fun m ↦ ((F).member m).polarized) (FixedDual) topBettiL
    TopBetti.ingredients.compare TopBetti.ingredients.e m

example (m : B) :
    HQ ((F).univ m).X (2 * f1_weilDegree ((F).univ m)) ≃ₗ[ℚ] (⋀[ℚ]^8 ((FixedDual).fiber m)) :=
  (topBettiMark m).trans (topBettiCohomologyMark m)

example (m : B) : HQ ((F).univ m).X 1 ≃ₗ[ℚ] (FixedDual).fiber m := topBettiDegreeOneMark m

#print axioms TopBetti.ingredients_nonempty
#print axioms TopBetti.ingredients_periods
#print axioms TopBetti.ingredients_transport

end HodgeLean.Foundations.Program.G34Native
