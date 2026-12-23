module
-- shake: keep-all

public import HodgeLean.Foundations.Program.G34Native.MarkedPlumbingL1Defs
public import HodgeLean.Foundations.Program.G34Native.MarkedPlumbingRetainedOperatorInputs
public import HodgeLean.Foundations.Program.G34Native.CurvePeriodContinuation
import HodgeLean.Foundations.Program.G34Native.RetainedPeriodMove
import HodgeLean.Foundations.Program.G34Native.MarkedPlumbingDiagonalDataDefs
import HodgeLean.Foundations.Program.HurwitzFamilyMarkedProofs

noncomputable section

open HodgeLean.Foundations.Program

namespace HodgeLean.Foundations.Program.G34Native.MarkedPlumbingL1Proofs

local notation "Slit" e =>
  marked_smoothing_domain (smoothing_power_neighborhood marked_plumbing_neighborhood e)

set_option maxHeartbeats 400000 in
private theorem periodOperators_of_flat_slit_action
    (e : Fin 17 → ℕ) (he : ∀ j, 0 < e j) (r : ℝ)
    (hmem : ∀ b : boundary_punctured 17, (∀ k, 0 < (b.val k).re) →
      (fun k ↦ (r : ℂ) * b.val k) ∈ (Slit e : Set (Fin 17 → ℂ)))
    (D : boundary_punctured 17 → GaloisCurveCover PrintedReflectionGroup 20)
    (hiso : ∀ b hb,
      let F := markedPlumbingTransportedFamily e he ⟨_, hmem b hb⟩
      ∃ A : (D b).C ≃ₜ F.C,
        (∀ x, F.map (A x) = (D b).map x) ∧
        (∀ (g : PrintedReflectionGroup) x, A (g • x) = g • A x))
    (P : ∀ b, b6m_H1 (D b).C ≃ₗ[ℤ] b3_periodLattice ℂ (D b).C)
    (hP : ∀ b (γ : b3_SmoothLoop ℂ (D b).C),
      P b (b6m_loopClass (D b).C γ) = b3_latticePeriod ℂ (D b).C γ)
    (move : ∀ {b c}, Path.Homotopic.Quotient b c → (D b).C ≃ₜ (D c).C)
    (hid : ∀ b (z : b6m_H1 (D b).C),
      b6m_H1Equiv (move (Path.Homotopic.Quotient.refl b)) z = z)
    (hcomp : ∀ {b c d} (p : Path.Homotopic.Quotient b c) (q : Path.Homotopic.Quotient c d)
      (z : b6m_H1 (D b).C),
      b6m_H1Equiv (move (p.trans q)) z = b6m_H1Equiv (move q) (b6m_H1Equiv (move p) z))
    (hdeck : ∀ {b c} (p : Path.Homotopic.Quotient b c) (g : PrintedReflectionGroup) (x : (D b).C),
      move p (g • x) = g • move p x) :
    let L := curvePeriodContinuation D P move hid hcomp
    ∃ a j : ∀ b, Module.End ℤ (L.fiber b),
      (∀ {b c} (path : Path.Homotopic.Quotient b c) (x : L.fiber b),
        L.transport path (a b x) = a c (L.transport path x)) ∧
      (∀ {b c} (path : Path.Homotopic.Quotient b c) (x : L.fiber b),
        L.transport path (j b x) = j c (L.transport path x)) ∧
      (∀ b x, a b (j b x) = j b (a b x)) ∧
      MarkedPlumbingL1Defs.SlitOperatorAgreement (markedPlumbingSlitIndex e he) r hmem L
        (fun b ↦ curvePeriodLinearAction (D b)) a j := by
  let L := curvePeriodContinuation D P move hid hcomp
  have hmark (b : boundary_punctured 17) (hb : ∀ k, 0 < (b.val k).re) :
      ∃ M : L.fiber b ≃ₗ[ℤ] b3_periodLattice ℂ
          (markedPlumbingSelectedCover e he ⟨_, hmem b hb⟩).C,
        ∀ g x, M (curvePeriodLinearAction (D b) g x) =
          curvePeriodAction (markedPlumbingSelectedCover e he ⟨_, hmem b hb⟩) g (M x) := by
    let t : ↥(Slit e) := ⟨_, hmem b hb⟩
    let F := markedPlumbingTransportedFamily e he t
    have identification := hiso b hb
    dsimp only at identification
    refine Exists.elim identification ?_
    intro A hA
    have input := markedPlumbing_retainedPeriodOperatorInputs e he (fun _ : Unit ↦ t) ()
    dsimp only at input
    refine Exists.elim input ?_
    intro M hM
    let N := retainedCoverPeriodMark (C := D b) (D := F) A
    refine ⟨N.trans M, ?_⟩
    intro g x
    change M (N (curvePeriodAction (D b) g x)) = _
    have hN : N (curvePeriodAction (D b) g x) = curvePeriodAction F g (N x) :=
      retainedCoverPeriodMark_action (C := D b) (D := F) A hA.2 g x
    exact (congrArg M hN).trans (hM g (N x))
  choose ambient hequiv using hmark
  obtain ⟨a, j, ha, hj, hcomm, hcoeff, hquadratic⟩ :=
    marked_period_operators_of_flat_action (markedPlumbingSlitIndex e he) r hmem L
      ambient (fun b ↦ curvePeriodLinearAction (D b))
      (hflat := curvePeriodContinuation_flat D P hP move hid hcomp hdeck)
      (hequiv := hequiv)
  exact ⟨a, j, ha, hj, hcomm, ambient, hequiv, hcoeff, hquadratic⟩

set_option maxHeartbeats 400000 in
public theorem markedPlumbing_periodOperators_of_slitIdentification_aux
    (e : Fin 17 → ℕ) (he : ∀ j, 0 < e j) (r : ℝ)
    (hmem : ∀ b : boundary_punctured 17, (∀ k, 0 < (b.val k).re) →
      (fun k ↦ (r : ℂ) * b.val k) ∈ (Slit e : Set (Fin 17 → ℂ)))
    (D : boundary_punctured 17 → GaloisCurveCover PrintedReflectionGroup 20)
    (hiso : ∀ b hb,
      let F := markedPlumbingTransportedFamily e he ⟨_, hmem b hb⟩
      ∃ A : (D b).C ≃ₜ F.C,
        (∀ x, F.map (A x) = (D b).map x) ∧
        (∀ (g : PrintedReflectionGroup) x, A (g • x) = g • A x))
    (P : ∀ b, b6m_H1 (D b).C ≃ₗ[ℤ] b3_periodLattice ℂ (D b).C)
    (hP : ∀ b (γ : b3_SmoothLoop ℂ (D b).C),
      P b (b6m_loopClass (D b).C γ) = b3_latticePeriod ℂ (D b).C γ)
    (move : ∀ {b c}, Path.Homotopic.Quotient b c → (D b).C ≃ₜ (D c).C)
    (hid : ∀ b (z : b6m_H1 (D b).C),
      b6m_H1Equiv (move (Path.Homotopic.Quotient.refl b)) z = z)
    (hcomp : ∀ {b c d} (p : Path.Homotopic.Quotient b c) (q : Path.Homotopic.Quotient c d)
      (z : b6m_H1 (D b).C),
      b6m_H1Equiv (move (p.trans q)) z = b6m_H1Equiv (move q) (b6m_H1Equiv (move p) z))
    (hdeck : ∀ {b c} (p : Path.Homotopic.Quotient b c) (g : PrintedReflectionGroup) (x : (D b).C),
      move p (g • x) = g • move p x)
    (hcompact : MarkedPlumbingL1Defs.CompactContinuationAgreement D move) :
    let L := curvePeriodContinuation D P move hid hcomp
    ∃ a j : ∀ b, Module.End ℤ (L.fiber b),
      (∀ {b c} (path : Path.Homotopic.Quotient b c) (x : L.fiber b),
        L.transport path (a b x) = a c (L.transport path x)) ∧
      (∀ {b c} (path : Path.Homotopic.Quotient b c) (x : L.fiber b),
        L.transport path (j b x) = j c (L.transport path x)) ∧
      (∀ b x, a b (j b x) = j b (a b x)) ∧
      MarkedPlumbingL1Defs.SlitOperatorAgreement (markedPlumbingSlitIndex e he) r hmem L
        (fun b ↦ curvePeriodLinearAction (D b)) a j :=
  periodOperators_of_flat_slit_action e he r hmem D hiso P hP move hid hcomp hdeck

#print axioms markedPlumbing_periodOperators_of_slitIdentification_aux

end HodgeLean.Foundations.Program.G34Native.MarkedPlumbingL1Proofs
