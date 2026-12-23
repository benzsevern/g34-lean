module
-- shake: keep-all

public import HodgeLean.Foundations.Program.G34Native.MarkedFullBasePrymTransport
public import HodgeLean.Foundations.Program.G34Native.CurvePeriodContinuation

public section

noncomputable section

open HodgeLean.Foundations.Program
open HodgeLean.Foundations.Library.Families.CompactChartContinuation

namespace HodgeLean.Foundations.Program.G34Native.MarkedFullBasePeriodOperators

open MarkedCompactTotal (PrintedFibreMonodromyAgreement printedCommonWindowFamily)
open MarkedFullBaseGlobalSheet (centreCover)
open MarkedPrintedBaseComparison (fullBaseIndex fullBaseIndex_eq_slit fullBasePeriods)
open MarkedFullBasePrymTransport (slitAmbientMark)
open MarkedPrintedUnitSlit (point select)

local notation "Printed" => markedPrintedGeometricPrymFamily

set_option maxHeartbeats 400000 in
theorem flatDeckAndSlitMark_aux
    (hcover : IsCoveringMap MarkedFullBaseGlobalSheet.projection)
    (hmono : PrintedFibreMonodromyAgreement)
    (walks : HasWalks (compactDeck (printedCommonWindowFamily hcover hmono))) :
    let L := fullBasePeriods hcover hmono walks
    let M := slitAmbientMark hcover hmono walks
    (∀ {b c} (path : Path.Homotopic.Quotient b c) (g : PrintedReflectionGroup)
      (x : L.fiber b),
      L.transport path (curvePeriodLinearAction (centreCover b) g x) =
        curvePeriodLinearAction (centreCover c) g (L.transport path x)) ∧
    (∀ b hb g x, M b hb (curvePeriodLinearAction (centreCover b) g x) =
      curvePeriodAction ((Printed).cover (select (point b hb))) g (M b hb x)) := by
  dsimp only
  refine ⟨?_, ?_⟩
  · intro b c path g x
    let F := printedCommonWindowFamily hcover hmono
    let laws := compactMove_continuation_laws F walks
    exact curvePeriodContinuation_flat centreCover
      (fun b ↦ CommonPrymVariation.periodMark (centreCover b))
      (fun b γ ↦ CommonPrymVariation.periodMark_loopClass (centreCover b) γ)
      (@compactMove F walks) laws.1
      (fun p q z ↦ laws.2.1 p q z) (fun p g x ↦ laws.2.2 p g x) path g x
  · intro b hb g x
    let L := fullBasePeriods hcover hmono walks
    let k := fullBaseIndex b
    have compat (k' : PrintedCoverIndex) (e : k = k') :
        let m : L.fiber b ≃ₗ[ℤ] b3_periodLattice ℂ ((Printed).cover k').C :=
          e ▸ (LinearEquiv.refl ℤ _ : L.fiber b ≃ₗ[ℤ]
            b3_periodLattice ℂ ((Printed).cover k).C)
        m (curvePeriodLinearAction (centreCover b) g x) =
          curvePeriodAction ((Printed).cover k') g (m x) := by
      cases e
      rfl
    exact compat (select (point b hb)) (fullBaseIndex_eq_slit b hb)

set_option maxHeartbeats 400000 in
theorem slitOperators_aux
    (hcover : IsCoveringMap MarkedFullBaseGlobalSheet.projection)
    (hmono : PrintedFibreMonodromyAgreement)
    (walks : HasWalks (compactDeck (printedCommonWindowFamily hcover hmono))) :
    let L := fullBasePeriods hcover hmono walks
    let M := slitAmbientMark hcover hmono walks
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
  let flat := flatDeckAndSlitMark_aux hcover hmono walks
  exact marked_period_operators_of_flat_action (W := MarkedPrintedUnitSlit.chart)
    select markedRootPlumbingRadius (fun b hb ↦ (point b hb).property)
    (fullBasePeriods hcover hmono walks) (slitAmbientMark hcover hmono walks)
    (fun b ↦ curvePeriodLinearAction (centreCover b))
    (fun p g x ↦ flat.1 p g x) flat.2

set_option maxHeartbeats 400000 in
theorem slitQuadraticEvaluation_aux
    (k : PrintedCoverIndex) :
    let D := (Printed).cover k
    let J := b4_groupEnd ℂ (C := D.C) ((Printed).factor k).quadratic_coefficient
    ∃ y : b3_periodLattice ℂ D.C, y ≠ 0 ∧ J y ≠ 0 ∧ J y ≠ y ∧
      J (J y) = (-3 : ℤ) • y := by
  intro D J
  let P := (Printed).factor k
  have hr : 0 < Module.finrank ℤ (P.lattice D) := by
    rw [show Module.finrank ℤ (P.lattice D) = 16 from (Printed).rank k]
    decide
  letI : Nontrivial (P.lattice D) := Module.nontrivial_of_finrank_pos hr
  obtain ⟨y, hy⟩ := exists_ne (0 : P.lattice D)
  have hyval : y.val ≠ 0 := fun h ↦ hy (Subtype.ext h)
  have hsq : J (J y.val) = (-3 : ℤ) • y.val := P.quadratic_sq y
  letI : Module.IsTorsionFree ℤ (b3_periodLattice ℂ D.C) := inferInstance
  refine ⟨y.val, hyval, ?_, ?_, hsq⟩
  · intro hz
    have h := hsq.symm.trans ((congrArg J hz).trans (map_zero J))
    exact smul_ne_zero (by decide : (-3 : ℤ) ≠ 0) hyval h
  · intro he
    have hId : J (J y.val) = y.val := (congrArg J he).trans he
    have hSmul : (-3 : ℤ) • y.val = (1 : ℤ) • y.val :=
      hsq.symm.trans (hId.trans (one_smul ℤ y.val).symm)
    exact (by decide : (-3 : ℤ) ≠ 1) (smul_left_injective ℤ hyval hSmul)

end HodgeLean.Foundations.Program.G34Native.MarkedFullBasePeriodOperators
