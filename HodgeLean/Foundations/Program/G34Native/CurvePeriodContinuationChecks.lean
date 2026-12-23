module
-- shake: keep-all

public import HodgeLean.Foundations.Program.G34Native.MarkedPlumbingRetainedOperatorInputs

public import HodgeLean.Foundations.Program.G34Native.CurvePeriodContinuation
public import HodgeLean.Foundations.Program.G34Native.MarkedPlumbingL1Proofs

import HodgeLean.Foundations.Program.G34Native.PrintedFactorRank
import HodgeLean.Foundations.Program.G34Native.MarkedPlumbingDiagonalDataDefs
import HodgeLean.Foundations.Program.G34Native.RetainedPeriodMove
import HodgeLean.Foundations.Program.HurwitzFamilyMarkedProofs
import Mathlib.Tactic.NormNum

noncomputable section

namespace HodgeLean.Foundations.Program.G34Native

private def periodMarkOfCoverEq {D E : GaloisCurveCover PrintedReflectionGroup 20}
    (h : D = E) : b3_periodLattice ℂ D.C ≃ₗ[ℤ] b3_periodLattice ℂ E.C :=
  h ▸ LinearEquiv.refl ℤ _

private theorem periodMarkOfCoverEq_action {D E : GaloisCurveCover PrintedReflectionGroup 20}
    (h : D = E) (g : PrintedReflectionGroup) (x : b3_periodLattice ℂ D.C) :
    periodMarkOfCoverEq h (curvePeriodLinearAction D g x) =
      curvePeriodAction E g (periodMarkOfCoverEq h x) := by
  cases h
  rfl

-- Transport preserves a distinction between a deck label and its inverse.
set_option maxHeartbeats 400000 in
example {B : Type*} [TopologicalSpace B] {G : Type} [Group G] [Fintype G] {n : ℕ}
    (D : B → GaloisCurveCover G n)
    (P : ∀ b, b6m_H1 (D b).C ≃ₗ[ℤ] b3_periodLattice ℂ (D b).C)
    (move : ∀ {b c}, Path.Homotopic.Quotient b c → (D b).C ≃ₜ (D c).C)
    (hid : ∀ b (z : b6m_H1 (D b).C),
      b6m_H1Equiv (move (Path.Homotopic.Quotient.refl b)) z = z)
    (hcomp : ∀ {b c d} (p : Path.Homotopic.Quotient b c) (q : Path.Homotopic.Quotient c d)
      (z : b6m_H1 (D b).C),
      b6m_H1Equiv (move (p.trans q)) z = b6m_H1Equiv (move q) (b6m_H1Equiv (move p) z))
    {b c : B} (p : Path.Homotopic.Quotient b c) (g : G) :
    let L := curvePeriodContinuation D P move hid hcomp
    ∀ (x : L.fiber b)
      (_hne : curvePeriodLinearAction (D b) g x ≠ curvePeriodLinearAction (D b) g⁻¹ x),
      L.transport p (curvePeriodLinearAction (D b) g x) ≠
        L.transport p (curvePeriodLinearAction (D b) g⁻¹ x) := by
  intro L x hne heq
  exact hne ((L.transport p).injective heq)

set_option maxHeartbeats 400000 in
private theorem periodScalar_ne_inverse (D : GaloisCurveCover PrintedReflectionGroup 20)
    (hD : HodgeLean.Papers.g34h_Nielsen (fun i ↦ printedMatrix (D.root i))) :
    ∃ x : b3_periodLattice ℂ D.C,
      curvePeriodLinearAction D printedQuadraticScalar x ≠
        curvePeriodLinearAction D printedQuadraticScalar⁻¹ x := by
  have hpos : 0 < Module.finrank ℤ ((printedCurveFactor D).lattice D) := by
    rw [printedCurveFactor_lattice_rank D hD]
    decide
  letI : Nontrivial ((printedCurveFactor D).lattice D) := Module.nontrivial_of_finrank_pos hpos
  obtain ⟨x, hx⟩ := exists_ne (0 : (printedCurveFactor D).lattice D)
  have hxval : x.val ≠ 0 := fun hz ↦ hx (Subtype.ext hz)
  refine ⟨x.val, ?_⟩
  intro heq
  let J := b4_groupEnd ℂ (C := D.C) printedQuadraticCoefficient
  have hJ : J x.val = 0 :=
    (congrArg (fun f : b3_periodLattice ℂ D.C →+ b3_periodLattice ℂ D.C ↦ f x.val)
      (printedQuadraticCoefficient_end D)).trans (sub_eq_zero.mpr heq)
  have hsq : (-3 : ℤ) • x.val = 0 :=
    (printedPrimitive_quadratic_sq D x).symm.trans ((congrArg J hJ).trans (map_zero J))
  letI : Module.IsTorsionFree ℤ (b3_periodLattice ℂ D.C) := inferInstance
  exact smul_ne_zero (by decide : (-3 : ℤ) ≠ 0) hxval hsq

-- The actual reference cover supplies a period class for the inverse-label check.
set_option maxHeartbeats 400000 in
example :
    let D := markedPrintedCover printedCoverBase
    ∃ x : b3_periodLattice ℂ D.C,
      curvePeriodLinearAction D printedQuadraticScalar x ≠
        curvePeriodLinearAction D printedQuadraticScalar⁻¹ x :=
  periodScalar_ne_inverse (markedPrintedCover printedCoverBase)
    (markedPrintedGeometricPrymFamily.nielsen printedCoverBase)

-- Use the integral period comparison on each fibre in the operator consumer.
set_option maxHeartbeats 400000 in
example
    {W : TopologicalSpace.Opens (Fin 17 → ℂ)}
    (s : marked_smoothing_domain W → PrintedCoverIndex)
    (r : ℝ)
    (hmem : ∀ b : boundary_punctured 17, (∀ k, 0 < (b.val k).re) →
      (fun k ↦ (r : ℂ) * b.val k) ∈ (marked_smoothing_domain W : Set (Fin 17 → ℂ)))
    (D : boundary_punctured 17 → GaloisCurveCover PrintedReflectionGroup 20)
    (hslit : ∀ b hb, D b = markedPrintedGeometricPrymFamily.cover (s ⟨_, hmem b hb⟩))
    (move : ∀ {b c}, Path.Homotopic.Quotient b c → (D b).C ≃ₜ (D c).C)
    (hid : ∀ b (z : b6m_H1 (D b).C),
      b6m_H1Equiv (move (Path.Homotopic.Quotient.refl b)) z = z)
    (hcomp : ∀ {b c d} (p : Path.Homotopic.Quotient b c) (q : Path.Homotopic.Quotient c d)
      (z : b6m_H1 (D b).C),
      b6m_H1Equiv (move (p.trans q)) z = b6m_H1Equiv (move q) (b6m_H1Equiv (move p) z))
    (hdeck : ∀ {b c} (p : Path.Homotopic.Quotient b c) (g : PrintedReflectionGroup) (x : (D b).C),
      move p (g • x) = g • move p x) :
    let P := fun b ↦ (b6m_period_comparison (D b).C).choose
    let L := curvePeriodContinuation D P move hid hcomp
    ∃ a j : ∀ b, Module.End ℤ (L.fiber b),
      (∀ {b c} (path : Path.Homotopic.Quotient b c) (x : L.fiber b),
        L.transport path (a b x) = a c (L.transport path x)) ∧
      (∀ {b c} (path : Path.Homotopic.Quotient b c) (x : L.fiber b),
        L.transport path (j b x) = j c (L.transport path x)) ∧
      (∀ b x, a b (j b x) = j b (a b x)) := by
  let P := fun b ↦ (b6m_period_comparison (D b).C).choose
  have hP : ∀ b (γ : b3_SmoothLoop ℂ (D b).C),
      P b (b6m_loopClass (D b).C γ) = b3_latticePeriod ℂ (D b).C γ :=
    fun b ↦ (b6m_period_comparison (D b).C).choose_spec
  let L := curvePeriodContinuation D P move hid hcomp
  obtain ⟨a, j, ha, hj, hcomm, _, _⟩ :=
    marked_period_operators_of_flat_action s r hmem L
      (fun b hb ↦ periodMarkOfCoverEq (hslit b hb))
      (fun b ↦ curvePeriodLinearAction (D b))
      (hflat := curvePeriodContinuation_flat D P hP move hid hcomp hdeck)
      (hequiv := fun b hb ↦ periodMarkOfCoverEq_action (hslit b hb))
  exact ⟨a, j, ha, hj, hcomm⟩

open HodgeLean.Foundations.Program

local notation "Slit" e =>
  marked_smoothing_domain (smoothing_power_neighborhood marked_plumbing_neighborhood e)

set_option maxHeartbeats 400000 in
/-- Construct the commuting flat period operators from slit identifications of the
printed compact fibres, with path transports fixed on integral homology and both
operators identified by the same equivariant slit marking.
Source: G34 v1.5 §3.2, Definition 3.2 and Lemma 3.3, and §8.1, Lemma 8.1 (TeX lines 185–204 and 467–473, checked against source).
Lemma 8.2 is formalized through `marked_common_powers_printed_logarithms`. -/
public theorem markedPlumbing_periodOperators_of_slitIdentification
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
  MarkedPlumbingL1Proofs.markedPlumbing_periodOperators_of_slitIdentification_aux
    e he r hmem D hiso P hP move hid hcomp hdeck hcompact

set_option maxHeartbeats 400000 in
example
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
  markedPlumbing_periodOperators_of_slitIdentification e he r hmem D hiso P hP move hid hcomp hdeck hcompact

#print axioms markedPlumbing_periodOperators_of_slitIdentification

-- The piecewise family jumps to the slit reference off the positive locus.
-- The general consumer above keeps a single family for paths across that boundary.
-- Use the retained comparison for the slit marks of the continuation.
set_option maxHeartbeats 400000 in
private theorem retainedPeriodOperators_aux
    (e : Fin 17 → ℕ) (he : ∀ j, 0 < e j) (r : ℝ)
    (hmem : ∀ b : boundary_punctured 17, (∀ k, 0 < (b.val k).re) →
      (fun k ↦ (r : ℂ) * b.val k) ∈ (Slit e : Set (Fin 17 → ℂ))) :
    let t : boundary_punctured 17 → ↥(Slit e) := fun b ↦
      if hb : ∀ k, 0 < (b.val k).re then ⟨_, hmem b hb⟩ else markedPlumbingSlitReference e he
    let D := fun b ↦ markedPlumbingTransportedFamily e he (t b)
    ∀ (P : ∀ b, b6m_H1 (D b).C ≃ₗ[ℤ] b3_periodLattice ℂ (D b).C)
    (hP : ∀ b (γ : b3_SmoothLoop ℂ (D b).C),
      P b (b6m_loopClass (D b).C γ) = b3_latticePeriod ℂ (D b).C γ)
    (move : ∀ {b c}, Path.Homotopic.Quotient b c → (D b).C ≃ₜ (D c).C)
    (hid : ∀ b (z : b6m_H1 (D b).C),
      b6m_H1Equiv (move (Path.Homotopic.Quotient.refl b)) z = z)
    (hcomp : ∀ {b c d} (p : Path.Homotopic.Quotient b c) (q : Path.Homotopic.Quotient c d)
      (z : b6m_H1 (D b).C),
      b6m_H1Equiv (move (p.trans q)) z = b6m_H1Equiv (move q) (b6m_H1Equiv (move p) z))
    (hdeck : ∀ {b c} (p : Path.Homotopic.Quotient b c) (g : PrintedReflectionGroup) (x : (D b).C),
      move p (g • x) = g • move p x),
    let L := curvePeriodContinuation D P move hid hcomp
    ∃ a j : ∀ b, Module.End ℤ (L.fiber b),
      (∀ {b c} (path : Path.Homotopic.Quotient b c) (x : L.fiber b),
        L.transport path (a b x) = a c (L.transport path x)) ∧
      (∀ {b c} (path : Path.Homotopic.Quotient b c) (x : L.fiber b),
        L.transport path (j b x) = j c (L.transport path x)) ∧
      (∀ b x, a b (j b x) = j b (a b x)) := by
  intro t D P hP move hid hcomp hdeck
  let L := curvePeriodContinuation D P move hid hcomp
  let MarkAt (b : boundary_punctured 17) (u : ↥(Slit e)) : Prop :=
    let S := markedPlumbingSelectedCover e he u
    ∃ M : b3_periodLattice ℂ (D b).C ≃ₗ[ℤ] b3_periodLattice ℂ S.C,
      ∀ g x, M (curvePeriodLinearAction (D b) g x) = curvePeriodAction S g (M x)
  have hmark (b : boundary_punctured 17) (hb : ∀ k, 0 < (b.val k).re) :
      ∃ M : L.fiber b ≃ₗ[ℤ] b3_periodLattice ℂ
          (markedPlumbingSelectedCover e he ⟨_, hmem b hb⟩).C,
        ∀ g x, M (curvePeriodLinearAction (D b) g x) =
          curvePeriodAction (markedPlumbingSelectedCover e he ⟨_, hmem b hb⟩) g (M x) := by
    have ht : t b = ⟨_, hmem b hb⟩ := dif_pos hb
    have h : MarkAt b (t b) := markedPlumbing_retainedPeriodOperatorInputs e he t b
    exact Eq.mp (congrArg (MarkAt b) ht) h
  choose ambient hequiv using hmark
  obtain ⟨a, j, ha, hj, hcomm, _, _⟩ :=
    marked_period_operators_of_flat_action (markedPlumbingSlitIndex e he) r hmem L
      ambient (fun b ↦ curvePeriodLinearAction (D b))
      (hflat := curvePeriodContinuation_flat D P hP move hid hcomp hdeck)
      (hequiv := hequiv)
  exact ⟨a, j, ha, hj, hcomm⟩

example (e : Fin 17 → ℕ) (he : ∀ j, 0 < e j) (r : ℝ)
    (hmem : ∀ b : boundary_punctured 17, (∀ k, 0 < (b.val k).re) →
      (fun k ↦ (r : ℂ) * b.val k) ∈ (Slit e : Set (Fin 17 → ℂ))) :=
  retainedPeriodOperators_aux e he r hmem
    (fun b ↦ (b6m_period_comparison _).choose)
    (fun b ↦ (b6m_period_comparison _).choose_spec)

set_option maxHeartbeats 400000 in
example (e : Fin 17 → ℕ) (he : ∀ j, 0 < e j) (r : ℝ)
    (hmem : ∀ b : boundary_punctured 17, (∀ k, 0 < (b.val k).re) →
      (fun k ↦ (r : ℂ) * b.val k) ∈ (Slit e : Set (Fin 17 → ℂ))) :
    let t : boundary_punctured 17 → ↥(Slit e) := fun b ↦
      if hb : ∀ k, 0 < (b.val k).re then ⟨_, hmem b hb⟩ else markedPlumbingSlitReference e he
    let D := fun b ↦ markedPlumbingTransportedFamily e he (t b)
    ∀ (P : ∀ b, b6m_H1 (D b).C ≃ₗ[ℤ] b3_periodLattice ℂ (D b).C)
    (hP : ∀ b (γ : b3_SmoothLoop ℂ (D b).C),
      P b (b6m_loopClass (D b).C γ) = b3_latticePeriod ℂ (D b).C γ),
    let move := @retainedPeriodMove e he r hmem
    let laws := retainedPeriodMove_laws e he r hmem
    let L := curvePeriodContinuation D P move laws.1 laws.2.1
    ∃ a j : ∀ b, Module.End ℤ (L.fiber b),
      (∀ {b c} (path : Path.Homotopic.Quotient b c) (x : L.fiber b),
        L.transport path (a b x) = a c (L.transport path x)) ∧
      (∀ {b c} (path : Path.Homotopic.Quotient b c) (x : L.fiber b),
        L.transport path (j b x) = j c (L.transport path x)) ∧
      (∀ b x, a b (j b x) = j b (a b x)) := by
  intro t D P hP move laws
  exact retainedPeriodOperators_aux e he r hmem P hP move laws.1 laws.2.1 laws.2.2

-- A finite endpoint model in which both legs and the deck shift act nontrivially.
example :
    let E := fun (a x : Nat) ↦ (x + a) % 7
    let move := fun a b x ↦ E b ((x + (7 - a)) % 7)
    let deck := E 3
    move 2 2 4 = 4 ∧
    move 2 1 4 = 3 ∧ move 5 1 (move 2 5 4) = 3 ∧
    move 2 5 (deck 4) = 3 ∧ deck (move 2 5 4) = 3 ∧
    E 4 (move 2 5 4) = 4 := by
  decide

private def positiveBoundaryPoint (x : ℝ) (hx : 0 < x) (hx₁ : x < 1) :
    boundary_punctured 17 :=
  ⟨fun _ ↦ (x : ℂ), fun _ ↦ by
    change 0 < ‖(x : ℂ)‖ ∧ ‖(x : ℂ)‖ < 1
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos hx]
    exact ⟨hx, hx₁⟩⟩

local notation "boundaryQuarter" => positiveBoundaryPoint (1 / 4) (by norm_num) (by norm_num)
local notation "boundaryHalf" => positiveBoundaryPoint (1 / 2) (by norm_num) (by norm_num)
local notation "boundaryThreeQuarters" => positiveBoundaryPoint (3 / 4) (by norm_num) (by norm_num)

example : boundaryQuarter ≠ boundaryHalf ∧ boundaryHalf ≠ boundaryThreeQuarters ∧
    boundaryQuarter ≠ boundaryThreeQuarters := by
  refine ⟨?_, ?_, ?_⟩ <;> intro h <;>
    have hx := congrArg (fun b : boundary_punctured 17 ↦ (b.val 0).re) h <;>
    norm_num [positiveBoundaryPoint] at hx

set_option maxHeartbeats 400000 in
private def referenceSignedPeriod (e : Fin 17 → ℕ) (he : ∀ j, 0 < e j) :
    {period : b3_periodLattice ℂ
      (markedPlumbingTransportedFamily e he (markedPlumbingSlitReference e he)).C //
      period ≠ 0} := by
  let G₀ := markedPlumbingTransportedPrymFamily e he
  let u := markedPlumbingSlitReference e he
  let C := G₀.cover u
  let L := (G₀.factor u).lattice C
  letI : Module.Finite ℤ (b3_periodLattice ℂ C.C) :=
    b3_periodLattice_finite (Module.finrank_self ℂ)
  letI : Module.Free ℤ (b3_periodLattice ℂ C.C) := b3_periodLattice_free
  letI : Module.Finite ℤ L := Module.Finite.of_injective L.subtype Subtype.val_injective
  letI : Module.Free ℤ L := Module.Free.of_basis
    (Submodule.basisOfPid (Module.Free.chooseBasis ℤ (b3_periodLattice ℂ C.C)) L).2
  let B := Module.finBasisOfFinrankEq ℤ L (G₀.rank u)
  refine ⟨(B 0).val, ?_⟩
  intro h
  exact B.ne_zero 0 (Subtype.ext h)

-- Use a signed reference period to specify the input and expected output
-- independently of the path maps under test.
set_option maxHeartbeats 400000 in
example (e : Fin 17 → ℕ) (he : ∀ j, 0 < e j) (r : ℝ)
    (hmem : ∀ b : boundary_punctured 17, (∀ k, 0 < (b.val k).re) →
      (fun k ↦ (r : ℂ) * b.val k) ∈ (Slit e : Set (Fin 17 → ℂ)))
    (p : Path.Homotopic.Quotient boundaryQuarter boundaryHalf)
    (q : Path.Homotopic.Quotient boundaryHalf boundaryThreeQuarters) :
    let b := boundaryQuarter
    let d := boundaryThreeQuarters
    let t : boundary_punctured 17 → ↥(Slit e) := fun b ↦
      if hb : ∀ k, 0 < (b.val k).re then ⟨_, hmem b hb⟩ else markedPlumbingSlitReference e he
    let C := (markedPlumbingTransportedFamily e he (markedPlumbingSlitReference e he)).C
    let P := (b6m_period_comparison C).choose
    let E := fun u ↦ ((markedPlumbingTransportedCompactIdentification e he u).choose_spec).choose
    let move := @retainedPeriodMove e he r hmem
    let period : b3_periodLattice ℂ C := (referenceSignedPeriod e he).val
    let w := fun a ↦ b6m_H1Equiv (E (t a)) (P.symm period)
    w b ≠ 0 ∧
    b6m_H1Equiv (move (Path.Homotopic.Quotient.refl b)) (w b) = w b ∧
    b6m_H1Equiv (move (p.trans q)) (w b) = w d ∧
    b6m_H1Equiv (move q) (b6m_H1Equiv (move p) (w b)) = w d ∧
    w d ≠ -w d := by
  intro b d t C P E move period w
  have hperiodNonzero : period ≠ 0 := (referenceSignedPeriod e he).property
  have hstep {a a' : boundary_punctured 17} (s : Path.Homotopic.Quotient a a') :
      b6m_H1Equiv (move s) (w a) = w a' := by
    have hmove : move s = (E (t a)).symm.trans (E (t a')) :=
      RetainedPeriodMoveProofs.retainedPeriodMove_eq_endpoint e he r hmem s
    simp only [hmove, ← b6m_H1Equiv_trans_aux, LinearEquiv.trans_apply, w,
      ← b6m_H1Equiv_symm_aux, LinearEquiv.symm_apply_apply]
  refine ⟨?_, hstep (Path.Homotopic.Quotient.refl b), hstep (p.trans q), ?_, ?_⟩
  · intro h
    apply hperiodNonzero
    apply P.symm.injective
    apply (b6m_H1Equiv (E (t b))).injective
    simpa only [map_zero, w] using h
  · rw [hstep p, hstep q]
  · intro h
    apply hperiodNonzero
    have hperiod : period = -period := by
      apply P.symm.injective
      apply (b6m_H1Equiv (E (t d))).injective
      simpa only [map_neg, w] using h
    apply Subtype.ext
    have hval : period.val = -period.val := congrArg Subtype.val hperiod
    funext form
    have hform : period.val form = -(period.val form) := congrFun hval form
    have hsum : period.val form + period.val form = 0 :=
      neg_eq_iff_add_eq_zero.mp hform.symm
    have hmul : (2 : ℂ) * period.val form = 0 := (two_mul _).trans hsum
    exact (mul_eq_zero.mp hmul).resolve_left (by norm_num)

#print axioms RetainedPeriodMoveProofs.retainedPeriodMove_eq_endpoint
#print axioms retainedPeriodMove_laws_aux
#print axioms retainedPeriodMove_laws

#print axioms retainedPeriodOperators_aux

end HodgeLean.Foundations.Program.G34Native
