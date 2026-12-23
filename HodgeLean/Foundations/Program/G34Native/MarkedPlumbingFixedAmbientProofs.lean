module
-- shake: keep-all

public import HodgeLean.Foundations.Program.G34Native.MarkedPlumbingActualApplication
public import HodgeLean.Foundations.Program.G34Native.MarkedFullBasePeriodOperators
public import HodgeLean.Foundations.Program.G34Native.MarkedT1Ambient

noncomputable section

open HodgeLean.Foundations.Program
open HodgeLean.Foundations.Library.Families.CompactChartContinuation

namespace HodgeLean.Foundations.Program.G34Native

open MarkedCompactTotal (printed_fibre_monodromy_agreement_actual)
open MarkedFullBaseGlobalSheet (centreCover global_projection_isCoveringMap)
open MarkedPrintedBaseComparison (fullBasePeriods)
open MarkedPrintedUnitSlit (point select)
open MarkedFullBasePrymTransport (slitAmbientMark)

local notation "actualCover" => global_projection_isCoveringMap
local notation "actualMonodromy" => printed_fibre_monodromy_agreement_actual
local notation "actualWalks" => (printedCommonWindow_hasWalks actualCover actualMonodromy)
local notation "actualPeriods" => (fullBasePeriods actualCover actualMonodromy actualWalks)
local notation "actualMark" => (slitAmbientMark actualCover actualMonodromy actualWalks)
local notation "Printed" => markedPrintedGeometricPrymFamily

namespace MarkedPlumbingFixedAmbientProofs

private theorem change_equivariant_mark {V : Type} [AddCommGroup V] [Module ℤ V]
    (D : GaloisCurveCover PrintedReflectionGroup 20)
    (R S : V ≃ₗ[ℤ] b3_periodLattice ℂ D.C)
    (ρ : PrintedReflectionGroup →* Module.End ℤ V)
    (hR : ∀ g x, R (ρ g x) = curvePeriodAction D g (R x))
    (hS : ∀ g x, S (ρ g x) = curvePeriodAction D g (S x))
    (c : PrintedReflectionGroup → ℤ) (x y : V)
    (h : R y = b4_groupEnd ℂ c (R x)) : S y = b4_groupEnd ℂ c (S x) := by
  classical
  let z : V := ∑ g, c g • ρ g x
  have equivariant (T : V ≃ₗ[ℤ] b3_periodLattice ℂ D.C)
      (hT : ∀ g u, T (ρ g u) = curvePeriodAction D g (T u)) :
      T z = b4_groupEnd ℂ c (T x) := by
    simp only [z, map_sum, map_zsmul, hT, b4_groupEnd,
      AddMonoidHom.finsetSum_apply, AddMonoidHom.zsmul_apply]
    rfl
  have hyz := R.injective (h.trans (equivariant R hR).symm)
  exact (congrArg S hyz).trans (equivariant S hS)

set_option maxHeartbeats 400000 in
public theorem markedPlumbing_actual_slitOperatorAgreement_fixedAmbient_aux
    (a j : ∀ b, Module.End ℤ ((actualPeriods).fiber b))
    (h : MarkedPlumbingL1Defs.SlitOperatorAgreement
      (markedPlumbingSlitIndex markedRootPlumbingExponent marked_root_transported_exponent_pos)
      markedRootPlumbingRadius (marked_root_plumbing_radius_mem markedRootPlumbingExponent)
      actualPeriods (fun b ↦ curvePeriodLinearAction (centreCover b)) a j) :
    let M := actualMark
    (∀ b hb g x, M b hb (curvePeriodLinearAction (centreCover b) g x) =
      curvePeriodAction ((Printed).cover (select (point b hb))) g (M b hb x)) ∧
      (∀ b hb x, M b hb (a b x) =
        b4_groupEnd ℂ ((Printed).factor (select (point b hb))).coefficient (M b hb x)) ∧
      (∀ b hb x, M b hb (j b x) =
        b4_groupEnd ℂ ((Printed).factor (select (point b hb))).quadratic_coefficient (M b hb x)) := by
  have hM := (MarkedFullBasePeriodOperators.flatDeckAndSlitMark
    actualCover actualMonodromy actualWalks).2
  obtain ⟨ambient, hDeck, ha, hj⟩ := h
  refine ⟨hM, ?_, ?_⟩
  · intro b hb x
    exact change_equivariant_mark ((Printed).cover (select (point b hb)))
      (ambient b hb) (actualMark b hb) (curvePeriodLinearAction (centreCover b))
      (hDeck b hb) (hM b hb) ((Printed).factor (select (point b hb))).coefficient
      x (a b x) (ha b hb x)
  · intro b hb x
    exact change_equivariant_mark ((Printed).cover (select (point b hb)))
      (ambient b hb) (actualMark b hb) (curvePeriodLinearAction (centreCover b))
      (hDeck b hb) (hM b hb) ((Printed).factor (select (point b hb))).quadratic_coefficient
      x (j b x) (hj b hb x)

set_option maxHeartbeats 400000 in
public theorem markedPlumbing_actual_periodOperators_fixedAmbient_aux :
    let L := actualPeriods
    let M := actualMark
    ∃ a j : ∀ b, Module.End ℤ (L.fiber b),
      (∀ {b c} (path : Path.Homotopic.Quotient b c) (x : L.fiber b),
        L.transport path (a b x) = a c (L.transport path x)) ∧
      (∀ {b c} (path : Path.Homotopic.Quotient b c) (x : L.fiber b),
        L.transport path (j b x) = j c (L.transport path x)) ∧
      (∀ b x, a b (j b x) = j b (a b x)) ∧
      (∀ b hb x, M b hb (a b x) =
        b4_groupEnd ℂ ((Printed).factor (select (point b hb))).coefficient (M b hb x)) ∧
      (∀ b hb x, M b hb (j b x) =
        b4_groupEnd ℂ ((Printed).factor (select (point b hb))).quadratic_coefficient (M b hb x)) := by
  exact MarkedFullBasePeriodOperators.slitOperators actualCover actualMonodromy actualWalks

#print axioms markedPlumbing_actual_slitOperatorAgreement_fixedAmbient_aux
#print axioms markedPlumbing_actual_periodOperators_fixedAmbient_aux

end MarkedPlumbingFixedAmbientProofs

end HodgeLean.Foundations.Program.G34Native
