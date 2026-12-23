module
-- shake: keep-all

public import HodgeLean.Foundations.Program.G34Native.PrintedCommonWindowWalks
public import HodgeLean.Foundations.Program.G34Native.MarkedCompactFibreMonodromy
public import HodgeLean.Foundations.Program.G34Native.MarkedRelativePrymData

/-! Implication from the printed compact continuation to a pathwise integral homology
agreement test for the L1 input. -/

noncomputable section

open HodgeLean.Foundations.Program

namespace HodgeLean.Foundations.Program.G34Native.MarkedPlumbingL1Defs

open MarkedCompactTotal (printedCommonWindowFamily printed_fibre_monodromy_agreement_actual)
open MarkedFullBaseGlobalSheet (centreCover global_projection_isCoveringMap)

local notation "B" => boundary_punctured 17
local notation "F" =>
  (printedCommonWindowFamily global_projection_isCoveringMap printed_fibre_monodromy_agreement_actual)
local notation "walks" =>
  (printedCommonWindow_hasWalks global_projection_isCoveringMap printed_fibre_monodromy_agreement_actual)

/-- The L1 path move induces the printed compact family's integral homology transport
on every path class, with the compact covers fixed to the printed family.
Source: G34 v1.5 §8.1, Lemmas 8.1–8.2 (checked against source). -/
@[expose] public def CompactContinuationAgreement
    (D : B → GaloisCurveCover PrintedReflectionGroup 20)
    (move : ∀ {b c : B}, Path.Homotopic.Quotient b c → (D b).C ≃ₜ (D c).C) : Prop :=
  ∃ hD : centreCover = D,
    cast (congrArg (fun E : B → GaloisCurveCover PrintedReflectionGroup 20 =>
      ∀ b c : B, Path.Homotopic.Quotient b c → b6m_H1 (E b).C ≃ₗ[ℤ] b6m_H1 (E c).C) hD)
      (fun _ _ p ↦ b6m_H1Equiv (compactMove F walks p)) =
        (fun b c p ↦ b6m_H1Equiv (move (b := b) (c := c) p))

/-- The existing printed compact path move supplies the L1 agreement.
Source: G34 v1.5 §8.1, Lemma 8.1 (checked against source). -/
public theorem compactContinuationAgreement_actual :
    CompactContinuationAgreement centreCover (fun p ↦ compactMove F walks p) :=
  ⟨rfl, rfl⟩

example : CompactContinuationAgreement centreCover (fun p ↦ compactMove F walks p) :=
  ⟨rfl, rfl⟩

local notation "Cover" => markedPrintedGeometricPrymFamily.cover
local notation "Factor" => markedPrintedGeometricPrymFamily.factor

/-- One equivariant slit marking identifies the two operators with the printed integral
group-ring numerators.
Source: G34 v1.5 §3.2, Definition 3.2 and Lemma 3.3 (checked against source). -/
@[expose] public def SlitOperatorAgreement
    {W : TopologicalSpace.Opens (Fin 17 → ℂ)}
    (s : marked_smoothing_domain W → PrintedCoverIndex) (r : ℝ)
    (hmem : ∀ b : B, (∀ k, 0 < (b.val k).re) →
      (fun k ↦ (r : ℂ) * b.val k) ∈ (marked_smoothing_domain W : Set (Fin 17 → ℂ)))
    (L : b2_LatticeLocalSystem B)
    (ρ : ∀ b, PrintedReflectionGroup →* Module.End ℤ (L.fiber b))
    (a j : ∀ b, Module.End ℤ (L.fiber b)) : Prop :=
  ∃ ambient : ∀ b hb, L.fiber b ≃ₗ[ℤ] b3_periodLattice ℂ (Cover (s ⟨_, hmem b hb⟩)).C,
    (∀ b hb g x, ambient b hb (ρ b g x) =
      curvePeriodAction (Cover (s ⟨_, hmem b hb⟩)) g (ambient b hb x)) ∧
    (∀ b hb x, ambient b hb (a b x) =
      b4_groupEnd ℂ (Factor (s ⟨_, hmem b hb⟩)).coefficient (ambient b hb x)) ∧
    (∀ b hb x, ambient b hb (j b x) =
      b4_groupEnd ℂ (Factor (s ⟨_, hmem b hb⟩)).quadratic_coefficient (ambient b hb x))

#print axioms CompactContinuationAgreement
#print axioms compactContinuationAgreement_actual
#print axioms SlitOperatorAgreement

end HodgeLean.Foundations.Program.G34Native.MarkedPlumbingL1Defs
