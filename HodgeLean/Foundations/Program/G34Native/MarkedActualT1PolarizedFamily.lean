module
-- shake: keep-all

public import HodgeLean.Foundations.Program.G34Native.MarkedT1PeriodData
public import HodgeLean.Foundations.Program.G34Native.MarkedActualMatchedCrossings
public import HodgeLean.Foundations.Program.G34Native.PrintedWindowActual

/-! Implication from the actual holomorphic filtration and matched crossings to
the polarized saturated Prym periods on the printed family. -/

noncomputable section

open HodgeLean.Foundations.Program

namespace HodgeLean.Foundations.Program.G34Native

local notation "actualCover" => MarkedFullBaseGlobalSheet.global_projection_isCoveringMap
local notation "actualMonodromy" => MarkedCompactTotal.printed_fibre_monodromy_agreement_actual
local notation "actualWalks" => printedCommonWindow_hasWalks actualCover actualMonodromy

local notation "H₀" => MarkedFullBasePrymTransport.periods actualCover actualMonodromy actualWalks
local notation "F₀" => MarkedFullBasePrymTransport.filtration actualCover actualMonodromy actualWalks
local notation "Q₀" => MarkedFullBasePrymTransport.form actualCover actualMonodromy actualWalks

set_option maxHeartbeats 400000 in
/-- The same periods, filtration and form as in `actual_t1_prym_lattice`, using the
actual holomorphic filtration and flatness from the oriented homology representatives.
Source: Weil classes on abelian sixfolds and eightfolds of Weil type for ℚ(√−3), v1.5, §3.2, proof of Lemma 3.5, and §8.1, Lemma 8.2 (checked against source). -/
public theorem actual_t1_polarized_family :
    b2_IsPolarizedTorusFamily (Fin 17 → ℂ) H₀ F₀ Q₀ := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, h⟩ := actual_t1_prym_lattice_of_matched
    PrintedWindowActual.full_base_ambient_holomorphic_actual
    MarkedActualMatchedCrossings.actual_hasMatchedCrossings
  exact h

#print axioms actual_t1_polarized_family

end HodgeLean.Foundations.Program.G34Native
