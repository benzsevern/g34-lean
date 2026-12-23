module
-- shake: keep-all

public import HodgeLean.Foundations.Program.G34Native.MarkedFullBasePrymTransport
public import HodgeLean.Foundations.Program.G34Native.MarkedPlumbingSlitPrym
public import HodgeLean.Foundations.Program.G34Native.MarkedPlumbingRetainedOperatorInputs

import HodgeLean.Foundations.Program.G34Native.RelativePrymPeriodsH1
import HodgeLean.Foundations.Program.G34Native.RelativePrymProjectorMark
import HodgeLean.Foundations.Program.G34Native.MarkedReferencePrymMotionDefs

import all HodgeLean.Foundations.Program.G34Native.MarkedPlumbingSlitPrymProofs

public section

noncomputable section

open HodgeLean.RealDefs HodgeLean.Adapters HodgeLean.Papers
open HodgeLean.Foundations.Program
open HodgeLean.Foundations.Library.Families.CompactChartContinuation

namespace HodgeLean.Foundations.Program.G34Native.MarkedFullBaseSlitPeriodComparison

open MarkedCompactTotal (PrintedFibreMonodromyAgreement printedCommonWindowFamily)
open MarkedFullBasePrymTransport (periods filtration form inclusion slitAmbientMark integralAssembly)
open MarkedPrintedUnitSlit (point select)

local notation "e" => markedRootPlumbingExponent
local notation "Printed" => markedPrintedGeometricPrymFamily

variable (hcover : IsCoveringMap MarkedFullBaseGlobalSheet.projection)
  (hmono : PrintedFibreMonodromyAgreement)
  (walks : HasWalks (compactDeck (printedCommonWindowFamily hcover hmono)))

local notation "L" => periods hcover hmono walks
local notation "k⟦" b "," hb "⟧" => select (point b hb)
local notation "t⟦" b "," hb "⟧" => MarkedPlumbingSlitPrym.chartPoint e b hb

set_option maxHeartbeats 400000 in
private theorem slitAmbientMark_numerator
    (b : boundary_punctured 17) (hb : ∀ j, 0 < (b.val j).re)
    (x : (MarkedPrintedBaseComparison.fullBasePeriods hcover hmono walks).fiber b) :
    slitAmbientMark hcover hmono walks b hb (MarkedFullBasePrymTransport.numerator hcover hmono walks b x) =
      b4_groupEnd ℂ ((Printed).factor (k⟦b,hb⟧)).coefficient
        (slitAmbientMark hcover hmono walks b hb x) := by
  let A := MarkedPrintedBaseComparison.fullBasePeriods hcover hmono walks
  let a := MarkedFullBasePrymTransport.numerator hcover hmono walks
  let k := MarkedPrintedBaseComparison.fullBaseIndex b
  have compat (k' : PrintedCoverIndex) (hk : k = k') :
      let m : A.fiber b ≃ₗ[ℤ] b3_periodLattice ℂ ((Printed).cover k').C :=
        hk ▸ (LinearEquiv.refl ℤ _ : A.fiber b ≃ₗ[ℤ] b3_periodLattice ℂ ((Printed).cover k).C)
      m (a b x) = b4_groupEnd ℂ ((Printed).factor k').coefficient (m x) := by
    cases hk
    rfl
  exact compat _ (MarkedPrintedBaseComparison.fullBaseIndex_eq_slit b hb)

set_option maxRecDepth 4000 in
set_option maxHeartbeats 400000 in
private theorem selectedPeriodMark
    {W : TopologicalSpace.Opens (Fin 17 → ℂ)}
    (s : marked_smoothing_domain W → PrintedCoverIndex) (r : ℝ)
    (hmem : ∀ b : boundary_punctured 17, (∀ j, 0 < (b.val j).re) →
      (fun j ↦ (r : ℂ) * b.val j) ∈ (marked_smoothing_domain W : Set (Fin 17 → ℂ)))
    (A : b2_LatticeLocalSystem (boundary_punctured 17))
    (a : ∀ b, Module.End ℤ (A.fiber b))
    (ambient : ∀ b hb, A.fiber b ≃ₗ[ℤ] b3_periodLattice ℂ
      ((Printed).cover (s ⟨_, hmem b hb⟩)).C)
    (ha : ∀ b hb x, ambient b hb (a b x) =
      b4_groupEnd ℂ ((Printed).factor (s ⟨_, hmem b hb⟩)).coefficient (ambient b hb x))
    (b : boundary_punctured 17) (hb : ∀ j, 0 < (b.val j).re) :
    let k := s ⟨_, hmem b hb⟩
    let D := (Printed).cover k
    let P := (Printed).factor k
    ∃ m : b63l_saturation (LinearMap.range (a b)) ≃+ P.lattice D,
      (∀ l, (m l).val = ambient b hb l.val) ∧
      ∀ l, selectedFactorPeriodsOfAmbient s r hmem A a ambient ha b hb l =
        MarkedPlumbingSlitPrym.factorPeriodMark D P (m l) :=
  selectedFactorPeriodsOfAmbient_mark s r hmem A a ambient ha b hb

set_option maxRecDepth 4000 in
set_option maxHeartbeats 400000 in
private theorem selectedPeriodEval
    {W : TopologicalSpace.Opens (Fin 17 → ℂ)}
    (s : marked_smoothing_domain W → PrintedCoverIndex) (r : ℝ)
    (hmem : ∀ b : boundary_punctured 17, (∀ j, 0 < (b.val j).re) →
      (fun j ↦ (r : ℂ) * b.val j) ∈ (marked_smoothing_domain W : Set (Fin 17 → ℂ)))
    (A : b2_LatticeLocalSystem (boundary_punctured 17))
    (a : ∀ b, Module.End ℤ (A.fiber b))
    (ambient : ∀ b hb, A.fiber b ≃ₗ[ℤ] b3_periodLattice ℂ
      ((Printed).cover (s ⟨_, hmem b hb⟩)).C)
    (ha : ∀ b hb x, ambient b hb (a b x) =
      b4_groupEnd ℂ ((Printed).factor (s ⟨_, hmem b hb⟩)).coefficient (ambient b hb x))
    (b : boundary_punctured 17) (hb : ∀ j, 0 < (b.val j).re)
    (p : b63l_saturation (LinearMap.range (a b)))
    (x : HQ ((Printed).toPrymFamily.fiber (s ⟨_, hmem b hb⟩)).X 1) (v : ℚ)
    (hx : b63g4_periodEval ((Printed).toPrymFamily.fiber (s ⟨_, hmem b hb⟩)).X
      (selectedFactorPeriodsOfAmbient s r hmem A a ambient ha b hb p) x = v) :
    let k := s ⟨_, hmem b hb⟩
    let D := (Printed).cover k
    let P := (Printed).factor k
    ∃ l : P.lattice D, l.val = ambient b hb p.val ∧ P.h1 D x l = v := by
  intro k D P
  refine Exists.elim (selectedPeriodMark s r hmem A a ambient ha b hb) ?_
  intro m hm
  refine ⟨m p, hm.1 p, ?_⟩
  have h := congrArg (fun l ↦ b63g4_periodEval (P.fiber D).X l x) (hm.2 p)
  exact (MarkedPlumbingSlitPrym.factorPeriodEval D P x (m p)).symm.trans (h.symm.trans hx)

set_option maxRecDepth 4000 in
set_option maxHeartbeats 400000 in
private theorem slitPrymMark_apply
    (b : boundary_punctured 17) (hb : ∀ j, 0 < (b.val j).re) (l : (L).fiber b) :
    MarkedFullBasePrymTransport.slitPrymMark hcover hmono walks b hb l =
      selectedFactorPeriodsOfAmbient select markedRootPlumbingRadius
        (fun b hb ↦ (point b hb).property)
        (MarkedPrintedBaseComparison.fullBasePeriods hcover hmono walks)
        (MarkedFullBasePrymTransport.numerator hcover hmono walks)
        (slitAmbientMark hcover hmono walks)
        (slitAmbientMark_numerator hcover hmono walks) b hb
        (MarkedFullBasePrymTransport.saturationMark hcover hmono walks b l) := by
  unfold MarkedFullBasePrymTransport.slitPrymMark
  exact selectedFactorPeriodsOfAmbient_trans_apply select markedRootPlumbingRadius
    (fun b hb ↦ (point b hb).property)
    (MarkedPrintedBaseComparison.fullBasePeriods hcover hmono walks)
    (MarkedFullBasePrymTransport.numerator hcover hmono walks)
    (slitAmbientMark hcover hmono walks)
    (slitAmbientMark_numerator hcover hmono walks) b hb
    (MarkedFullBasePrymTransport.saturationMark hcover hmono walks b) l

set_option maxHeartbeats 400000 in
private theorem printedPeriod
    (h : b2_IsPolarizedTorusFamily (Fin 17 → ℂ)
      L (filtration hcover hmono walks) (form hcover hmono walks))
    (b : boundary_punctured 17) (hb : ∀ j, 0 < (b.val j).re)
    (x : b2b_dual ((L).fiber b)) (l : (L).fiber b) :
    let k := k⟦b,hb⟧
    let D := (Printed).cover k
    let P := (Printed).factor k
    ∃ l' : P.lattice D,
      l'.val = slitAmbientMark hcover hmono walks b hb (inclusion hcover hmono walks b l) ∧
      P.h1 D ((integralAssembly hcover hmono walks h).choose b hb x) l' = x l := by
  let A := MarkedPrintedBaseComparison.fullBasePeriods hcover hmono walks
  let a := MarkedFullBasePrymTransport.numerator hcover hmono walks
  let ambient := slitAmbientMark hcover hmono walks
  let p := MarkedFullBasePrymTransport.saturationMark hcover hmono walks b l
  let hmem := fun b hb ↦ (point b hb).property
  let ha := slitAmbientMark_numerator hcover hmono walks
  let c := (integralAssembly hcover hmono walks h).choose b hb x
  refine selectedPeriodEval select markedRootPlumbingRadius hmem A a ambient ha b hb p c (x l) ?_
  have hmark := slitPrymMark_apply hcover hmono walks b hb l
  have heval := (integralAssembly hcover hmono walks h).choose_spec.1 b hb x l
  exact (congrArg (fun q ↦ b63g4_periodEval ((Printed).toPrymFamily.fiber (k⟦b,hb⟧)).X q c)
    hmark.symm).trans heval

set_option maxHeartbeats 400000 in
private theorem retainedSlitMark
    (he : ∀ j, 0 < e j)
    (b : boundary_punctured 17) (hb : ∀ j, 0 < (b.val j).re) :
    let t := t⟦b,hb⟧
    let k := k⟦b,hb⟧
    let C := (markedPlumbingTransportedPrymFamily e he).cover t
    let D := (Printed).cover k
    ∃ (E : C.C ≃ₜ D.C) (m : (L).fiber b ≃+ MarkedPlumbingSlitPrym.Homology e he t),
      (∀ z, D.map (E z) = C.map z) ∧
      (∀ g x, retainedCoverPeriodMark (C := C) (D := D) E (curvePeriodLinearAction C g x) =
        curvePeriodAction D g (retainedCoverPeriodMark (C := C) (D := D) E x)) ∧
      ∀ l, retainedCoverPeriodMark (C := C) (D := D) E (m l).val =
        slitAmbientMark hcover hmono walks b hb (inclusion hcover hmono walks b l) := by
  intro t k C D
  let G := markedPlumbingTransportedPrymFamily e he
  let B := G.factor t
  let P := (Printed).factor k
  have comparison := markedPlumbing_retainedPeriodComparison e he t
  dsimp only at comparison
  refine Exists.elim comparison ?_
  intro E hE
  have hbase := hE.1
  have hdeck := hE.2.1
  let M := retainedCoverPeriodMark (C := C) (D := D) E
  have ha : B.coefficient = P.coefficient := (G.coefficient_fixed t).trans
    ((Printed).coefficient_fixed k).symm
  have hd : B.denominator = P.denominator := (G.denominator_fixed t).trans
    ((Printed).denominator_fixed k).symm
  have hcomm (x : b3_periodLattice ℂ C.C) :
      M (b4_groupEnd ℂ B.coefficient x) = b4_groupEnd ℂ P.coefficient (M x) := by
    rw [← ha]
    simp only [b4_groupEnd, AddMonoidHom.finsetSum_apply, AddMonoidHom.zsmul_apply,
      map_sum, map_zsmul]
    exact Finset.sum_congr rfl fun g _ ↦ congrArg (B.coefficient g • ·) (hdeck g x)
  let R : B.lattice C ≃+ P.lattice D :=
    MarkedReferencePrymMotion.MarkedReferencePrymMotionDefs.restrictProjectorMark M.toAddEquiv
      (b4_groupEnd ℂ B.coefficient) (b4_groupEnd ℂ P.coefficient)
      B.denominator P.denominator hd hcomm
  let Pmark : (L).fiber b →+ b3_periodLattice ℂ D.C :=
    (slitAmbientMark hcover hmono walks b hb).toAddEquiv.toAddMonoidHom.comp
      (inclusion hcover hmono walks b)
  have hcompat := slitAmbientMark_numerator hcover hmono walks b hb
  let S := saturatedProjectorMarkOfAmbient
    (MarkedFullBasePrymTransport.numerator hcover hmono walks b)
    (b4_groupEnd ℂ (C := D.C) P.coefficient) P.denominator P.denominator_ne_zero P.projector_sq
    (slitAmbientMark hcover hmono walks b hb) hcompat
  let m := ((MarkedFullBasePrymTransport.saturationMark hcover hmono walks b).trans
    S.toAddEquiv).trans R.symm
  refine ⟨E, m, hbase, hdeck, fun l ↦ ?_⟩
  let p := MarkedFullBasePrymTransport.saturationMark hcover hmono walks b l
  change (R (R.symm (S p))).val = Pmark l
  calc
    (R (R.symm (S p))).val = (S p).val :=
      congrArg Subtype.val (R.apply_symm_apply (S p))
    _ = Pmark l := saturatedProjectorMarkOfAmbient_apply_coe _ _ _ _ _ _ hcompat p

set_option maxHeartbeats 400000 in
private theorem plumbingEval (he : ∀ j, 0 < e j)
    (mark : ∀ b hb, (L).fiber b ≃+ MarkedPlumbingSlitPrym.Homology e he (t⟦b,hb⟧))
    (b : boundary_punctured 17) (hb : ∀ j, 0 < (b.val j).re)
    (x : b2b_dual ((L).fiber b)) (l : (L).fiber b) :
    let G := markedPlumbingTransportedPrymFamily e he
    let t := t⟦b,hb⟧
    (G.factor t).h1 (G.cover t) (MarkedPlumbingSlitPrym.cmp e he L mark b hb x) (mark b hb l) =
      x l := by
  exact MarkedPlumbingSlitPrym.slitCharacterEval e he L mark b hb x l

private theorem chooseMark {A : Type*} {H : A → Prop}
    {E M : ∀ b, H b → Type*}
    {R : ∀ b hb, E b hb → M b hb → Prop}
    (h : ∀ b hb, ∃ (lift : E b hb) (mark : M b hb), R b hb lift mark) :
    ∃ mark : ∀ b hb, M b hb, ∀ b hb, ∃ lift : E b hb, R b hb lift (mark b hb) := by
  choose lift mark hm using h
  exact ⟨mark, fun b hb ↦ ⟨lift b hb, hm b hb⟩⟩

set_option maxHeartbeats 400000 in
theorem compare_in_retained_period_coordinates_aux
    (hcover : IsCoveringMap MarkedFullBaseGlobalSheet.projection)
    (hmono : PrintedFibreMonodromyAgreement)
    (walks : HasWalks (compactDeck (printedCommonWindowFamily hcover hmono)))
    (h : b2_IsPolarizedTorusFamily (Fin 17 → ℂ)
      (periods hcover hmono walks) (filtration hcover hmono walks) (form hcover hmono walks))
    (he : ∀ j, 0 < markedRootPlumbingExponent j) :
    ∃ mark : ∀ b hb, (periods hcover hmono walks).fiber b ≃+
        MarkedPlumbingSlitPrym.Homology e he (MarkedPlumbingSlitPrym.chartPoint e b hb),
      ∀ (b : boundary_punctured 17) (hb : ∀ j, 0 < (b.val j).re),
        let t := MarkedPlumbingSlitPrym.chartPoint e b hb
        let k := select (point b hb)
        let C := (markedPlumbingTransportedPrymFamily e he).cover t
        let D := (Printed).cover k
        let B := (markedPlumbingTransportedPrymFamily e he).factor t
        let P := (Printed).factor k
        ∃ E : C.C ≃ₜ D.C,
          (∀ z, D.map (E z) = C.map z) ∧
          (∀ g x,
            retainedCoverPeriodMark (C := C) (D := D) E (curvePeriodLinearAction C g x) =
              curvePeriodAction D g (retainedCoverPeriodMark (C := C) (D := D) E x)) ∧
          (∀ l : (periods hcover hmono walks).fiber b,
            retainedCoverPeriodMark (C := C) (D := D) E (mark b hb l) =
              slitAmbientMark hcover hmono walks b hb (inclusion hcover hmono walks b l)) ∧
          ∀ (x : b2b_dual ((periods hcover hmono walks).fiber b))
            (l : (periods hcover hmono walks).fiber b),
            ∃ l' : P.lattice D,
              (l' : b3_periodLattice ℂ D.C) =
                slitAmbientMark hcover hmono walks b hb (inclusion hcover hmono walks b l) ∧
              P.h1 D ((integralAssembly hcover hmono walks h).choose b hb x) l' =
                B.h1 C (MarkedPlumbingSlitPrym.cmp e he (periods hcover hmono walks) mark b hb x) (mark b hb l) := by
  have marks := chooseMark (retainedSlitMark hcover hmono walks he)
  refine Exists.elim marks ?_
  intro mark hm
  refine ⟨mark, ?_⟩
  intro b hb t k C D B P
  refine Exists.elim (hm b hb) ?_
  intro E hE
  refine ⟨E, hE.1, hE.2.1, hE.2.2, fun x l ↦ ?_⟩
  have period := printedPeriod hcover hmono walks h b hb x l
  dsimp only at period
  refine Exists.elim period ?_
  intro l' hl'
  exact ⟨l', hl'.1, hl'.2.trans (plumbingEval hcover hmono walks he mark b hb x l).symm⟩

#print axioms compare_in_retained_period_coordinates_aux

end HodgeLean.Foundations.Program.G34Native.MarkedFullBaseSlitPeriodComparison
