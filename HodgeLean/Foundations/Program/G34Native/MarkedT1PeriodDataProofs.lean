module
-- shake: keep-all

public import HodgeLean.Foundations.Program.G34Native.MarkedT1Ambient
public import HodgeLean.Foundations.Program.G34Native.MarkedT1NamedOperators
public import HodgeLean.Foundations.Program.G34Native.MarkedFullBasePlaneStabilityActionProofs
public import HodgeLean.Foundations.Program.G34Native.MarkedFullBaseAmbientPolarization
public import HodgeLean.Foundations.Program.G34Native.MarkedFullBaseSlitFiltration
public import HodgeLean.Foundations.Program.G34Native.MarkedFullBaseSlitPeriodComparison
public import HodgeLean.Foundations.Program.G34Native.MarkedFullBaseIntersection
public import HodgeLean.Foundations.Program.G34Native.MarkedFullBaseAmbientFlat

import HodgeLean.Foundations.Program.G34Native.MarkedFullBaseIntersectionProofs

noncomputable section

open HodgeLean.Foundations.Program HodgeLean.RealDefs HodgeLean.Adapters
open scoped TensorProduct
namespace HodgeLean.Foundations.Program.G34Native

open MarkedCompactTotal (printed_fibre_monodromy_agreement_actual)
open MarkedFullBaseGlobalSheet (centreCover global_projection_isCoveringMap)
open MarkedPrintedBaseComparison (fullBaseIndex fullBasePeriods)
open MarkedPrintedUnitSlit (point select)

local notation "covering" => global_projection_isCoveringMap
local notation "monodromy" => printed_fibre_monodromy_agreement_actual
local notation "walks" => (printedCommonWindow_hasWalks covering monodromy)
local notation "L" => (fullBasePeriods covering monodromy walks)
local notation "H₀" => (MarkedFullBasePrymTransport.periods covering monodromy walks)
local notation "F₀" => (MarkedFullBasePrymTransport.filtration covering monodromy walks)
local notation "Q₀" => (MarkedFullBasePrymTransport.form covering monodromy walks)
local notation "ambient" => (MarkedT1Ambient.actualSlitAmbientMark covering monodromy walks)
local notation "includePeriod" => (MarkedFullBasePrymTransport.inclusion covering monodromy walks)
local notation "numerator" => (MarkedFullBasePrymTransport.numerator covering monodromy walks)
local notation "quadratic" => (fun b ↦ AddMonoidHom.toIntLinearMap
  (b4_groupEnd ℂ (C := GaloisCurveCover.C (centreCover b))
    (CurveFactorData.quadratic_coefficient
      (GeometricPrymFamily.factor markedPrintedGeometricPrymFamily (fullBaseIndex b)))))
local notation "Family" => markedPrintedGeometricPrymFamily.toPrymFamily

set_option maxHeartbeats 400000 in
private theorem actual_t1_prym_lattice_of_ambient_flat
    (hhol : (L).IsHolomorphicSubbundle (Fin 17 → ℂ) (CommonPrymVariation.filtration fullBaseIndex))
    (hflat : ∀ (b c : boundary_punctured 17) (path : Path.Homotopic.Quotient b c)
      (x y : (L).fiber b),
      CommonPrymVariation.form fullBaseIndex c ((L).transport path x) ((L).transport path y) =
        CommonPrymVariation.form fullBaseIndex b x y) :
    ∃ (H : b2_LatticeLocalSystem (boundary_punctured 17))
      (e : ∀ b, H.fiber b ≃+ b63l_saturation (LinearMap.range (numerator b)))
      (J : ∀ b, Module.End ℤ (H.fiber b))
      (identify : ∀ b, H.fiber b ≃+ (H₀).fiber b)
      (periods : ∀ b hb, H.fiber b ≃+ b2_abelianLattice ((Family).fiber (select (point b hb))).X),
      (∀ {b c} (path : Path.Homotopic.Quotient b c) (x : H.fiber b),
        (e c (H.transport path x) : (L).fiber c) = (L).transport path (e b x : (L).fiber b)) ∧
      (∀ b (x : H.fiber b), (e b (J b x) : (L).fiber b) = quadratic b (e b x : (L).fiber b)) ∧
      (∀ {b c} (path : Path.Homotopic.Quotient b c) (x : H.fiber b),
        H.transport path (J b x) = J c (H.transport path x)) ∧
      (∀ b (x : H.fiber b), includePeriod b (identify b x) = (e b x : (L).fiber b)) ∧
      (∀ b hb, periods b hb = (identify b).trans
        (MarkedFullBasePrymTransport.slitPrymMark covering monodromy walks b hb)) ∧
      b2_IsPolarizedTorusFamily (Fin 17 → ℂ) H₀ F₀ Q₀ := by
  let slitMark := MarkedFullBasePrymTransport.slitAmbientMark covering monodromy walks
  let sat := MarkedFullBasePrymTransport.saturationMark covering monodromy walks
  obtain ⟨H, e, J, htransport, haction, hactionFlat, _⟩ :=
    marked_relative_prym_lattice select markedRootPlumbingRadius
      (fun b hb ↦ (point b hb).property) L numerator quadratic
      (fun p x ↦ marked_t1_named_numerator_flat p x)
      (fun p x ↦ marked_t1_named_quadratic_flat p x)
      marked_t1_named_commute slitMark
      (MarkedFullBasePlaneStabilityActionProofs.slitAmbient_numerator covering monodromy walks)
  let identify (b : boundary_punctured 17) := (e b).trans (sat b).symm
  let periods := fun b hb ↦ (identify b).trans
    (MarkedFullBasePrymTransport.slitPrymMark covering monodromy walks b hb)
  refine ⟨H, e, J, identify, periods, htransport, haction, hactionFlat, ?_, fun _ _ ↦ rfl, ?_⟩
  · intro b x
    change (sat b ((sat b).symm (e b x))).val = (e b x).val
    exact congrArg Subtype.val ((sat b).apply_symm_apply (e b x))
  · exact MarkedFullBasePrymTransport.polarizedFamily_of_ambient covering monodromy walks
      (MarkedFullBaseAmbientPolarization.full_base_ambient_polarization_of_holomorphic_and_flat
        covering monodromy walks hhol hflat)

set_option maxHeartbeats 400000 in
public theorem actual_t1_prym_lattice_aux
    (hhol : (L).IsHolomorphicSubbundle (Fin 17 → ℂ) (CommonPrymVariation.filtration fullBaseIndex))
    (hcross : MarkedFullBaseIntersection.PreservesCrossingSigns covering monodromy walks) :
    ∃ (H : b2_LatticeLocalSystem (boundary_punctured 17))
      (e : ∀ b, H.fiber b ≃+ b63l_saturation (LinearMap.range (numerator b)))
      (J : ∀ b, Module.End ℤ (H.fiber b))
      (identify : ∀ b, H.fiber b ≃+ (H₀).fiber b)
      (periods : ∀ b hb, H.fiber b ≃+ b2_abelianLattice ((Family).fiber (select (point b hb))).X),
      (∀ {b c} (path : Path.Homotopic.Quotient b c) (x : H.fiber b),
        (e c (H.transport path x) : (L).fiber c) = (L).transport path (e b x : (L).fiber b)) ∧
      (∀ b (x : H.fiber b), (e b (J b x) : (L).fiber b) = quadratic b (e b x : (L).fiber b)) ∧
      (∀ {b c} (path : Path.Homotopic.Quotient b c) (x : H.fiber b),
        H.transport path (J b x) = J c (H.transport path x)) ∧
      (∀ b (x : H.fiber b), includePeriod b (identify b x) = (e b x : (L).fiber b)) ∧
      (∀ b hb, periods b hb = (identify b).trans
        (MarkedFullBasePrymTransport.slitPrymMark covering monodromy walks b hb)) ∧
      b2_IsPolarizedTorusFamily (Fin 17 → ℂ) H₀ F₀ Q₀ :=
  actual_t1_prym_lattice_of_ambient_flat hhol
    (MarkedFullBaseIntersection.fullBaseIntersectionFlat covering monodromy walks hcross)

set_option maxHeartbeats 400000 in
/-- Assemble the marked saturated Prym lattice using flatness from matched crossings.
Source: Weil classes on abelian sixfolds and eightfolds of Weil type for ℚ(√−3),
G34 v1.5, §3.2, proof of Lemma 3.5 (checked against source). -/
public theorem actual_t1_prym_lattice_of_matched
    (hhol : (L).IsHolomorphicSubbundle (Fin 17 → ℂ) (CommonPrymVariation.filtration fullBaseIndex))
    (hgeom : MarkedFullBaseAmbientFlat.HasMatchedCrossings covering monodromy walks) :
    ∃ (H : b2_LatticeLocalSystem (boundary_punctured 17))
      (e : ∀ b, H.fiber b ≃+ b63l_saturation (LinearMap.range (numerator b)))
      (J : ∀ b, Module.End ℤ (H.fiber b))
      (identify : ∀ b, H.fiber b ≃+ (H₀).fiber b)
      (periods : ∀ b hb, H.fiber b ≃+ b2_abelianLattice ((Family).fiber (select (point b hb))).X),
      (∀ {b c} (path : Path.Homotopic.Quotient b c) (x : H.fiber b),
        (e c (H.transport path x) : (L).fiber c) = (L).transport path (e b x : (L).fiber b)) ∧
      (∀ b (x : H.fiber b), (e b (J b x) : (L).fiber b) = quadratic b (e b x : (L).fiber b)) ∧
      (∀ {b c} (path : Path.Homotopic.Quotient b c) (x : H.fiber b),
        H.transport path (J b x) = J c (H.transport path x)) ∧
      (∀ b (x : H.fiber b), includePeriod b (identify b x) = (e b x : (L).fiber b)) ∧
      (∀ b hb, periods b hb = (identify b).trans
        (MarkedFullBasePrymTransport.slitPrymMark covering monodromy walks b hb)) ∧
      b2_IsPolarizedTorusFamily (Fin 17 → ℂ) H₀ F₀ Q₀ :=
  actual_t1_prym_lattice_of_ambient_flat hhol
    (MarkedFullBaseAmbientFlat.flat_of_matchedCrossings covering monodromy walks hgeom)

private theorem transport_marking_exists
    {B : Type} {Valid : B → Prop} {Mark : ∀ b, Valid b → Type} {Witness : Type}
    (P : Witness → ∀ b (hb : Valid b), Mark b hb → Prop)
    {m n : ∀ b (hb : Valid b), Mark b hb}
    (hmn : ∀ b hb, m b hb = n b hb)
    (h : ∃ w, ∀ b hb, P w b hb (m b hb)) :
    ∃ w, ∀ b hb, P w b hb (n b hb) :=
  h.imp fun _ hw b hb ↦ hmn b hb ▸ hw b hb

set_option maxHeartbeats 400000 in
-- choice-def: the comparison is the one characterized by integralAssembly.choose_spec.1.
private def retained_square_at
    (h : b2_IsPolarizedTorusFamily (Fin 17 → ℂ) H₀ F₀ Q₀)
    (he : ∀ j, 0 < markedRootPlumbingExponent j)
    (mark : ∀ (b : boundary_punctured 17) (hb : ∀ j, 0 < (b.val j).re), (H₀).fiber b ≃+
      MarkedPlumbingSlitPrym.Homology markedRootPlumbingExponent he
        (MarkedPlumbingSlitPrym.chartPoint markedRootPlumbingExponent b hb))
    (b : boundary_punctured 17) (hb : ∀ j, 0 < (b.val j).re) (m : (L).fiber b ≃ₗ[ℤ] b3_periodLattice ℂ
      (markedPrintedGeometricPrymFamily.cover (select (point b hb))).C) : Prop :=
    let compare := (MarkedFullBasePrymTransport.integralAssembly covering monodromy walks h).choose
    let t := MarkedPlumbingSlitPrym.chartPoint markedRootPlumbingExponent b hb
    let k := select (point b hb)
    let P := markedPrintedGeometricPrymFamily.factor k
    let D := markedPrintedGeometricPrymFamily.cover k
    let R := markedPlumbingTransportedPrymFamily markedRootPlumbingExponent he
    ∃ E : (R.cover t).C ≃ₜ D.C,
      (∀ z, D.map (E z) = (R.cover t).map z) ∧
      (∀ g x,
        retainedCoverPeriodMark (C := R.cover t) (D := D) E
          (curvePeriodLinearAction (R.cover t) g x) =
        curvePeriodAction D g
          (retainedCoverPeriodMark (C := R.cover t) (D := D) E x)) ∧
      (∀ l : (H₀).fiber b,
        retainedCoverPeriodMark (C := R.cover t) (D := D) E (mark b hb l) =
          m (includePeriod b l)) ∧
      ∀ (x : b2b_dual ((H₀).fiber b)) (l : (H₀).fiber b),
        ∃ l' : P.lattice D,
          (l' : b3_periodLattice ℂ D.C) = m (includePeriod b l) ∧
          P.h1 D (compare b hb x) l' = (R.factor t).h1 (R.cover t)
            (MarkedPlumbingSlitPrym.cmp markedRootPlumbingExponent he H₀ mark b hb x) (mark b hb l)

set_option maxHeartbeats 400000 in
private theorem retained_square_of_integrated_mark
    (h : b2_IsPolarizedTorusFamily (Fin 17 → ℂ) H₀ F₀ Q₀) (he : ∀ j, 0 < markedRootPlumbingExponent j) :
    ∃ mark : (∀ (b : boundary_punctured 17) (hb : ∀ j, 0 < (b.val j).re), (H₀).fiber b ≃+
      MarkedPlumbingSlitPrym.Homology markedRootPlumbingExponent he
        (MarkedPlumbingSlitPrym.chartPoint markedRootPlumbingExponent b hb)),
      ∀ b hb, retained_square_at h he mark b hb (ambient b hb) := by
  let old : ∀ (b : boundary_punctured 17) (hb : ∀ j, 0 < (b.val j).re), (L).fiber b ≃ₗ[ℤ] b3_periodLattice ℂ
      (markedPrintedGeometricPrymFamily.cover (select (point b hb))).C :=
    MarkedFullBasePrymTransport.slitAmbientMark covering monodromy walks
  have hw : ∃ mark : (∀ (b : boundary_punctured 17) (hb : ∀ j, 0 < (b.val j).re), (H₀).fiber b ≃+
      MarkedPlumbingSlitPrym.Homology markedRootPlumbingExponent he
        (MarkedPlumbingSlitPrym.chartPoint markedRootPlumbingExponent b hb)),
      ∀ b hb, retained_square_at h he mark b hb (old b hb) :=
    MarkedFullBaseSlitPeriodComparison.compare_in_retained_period_coordinates
      covering monodromy walks h he
  exact transport_marking_exists (retained_square_at h he)
    (MarkedT1Ambient.slitAmbientMark_eq_integrated covering monodromy walks) hw

set_option maxHeartbeats 400000 in
public theorem actual_t1_slit_filtration_aux
    (h : b2_IsPolarizedTorusFamily (Fin 17 → ℂ) H₀ F₀ Q₀)
    (he : ∀ j, 0 < markedRootPlumbingExponent j) :
    let V := b2b_vhs (Fin 17 → ℂ) H₀ F₀ Q₀ h
    let compare := (MarkedFullBasePrymTransport.integralAssembly covering monodromy walks h).choose
    (∀ b hb, (V.F 1 b).map ((compare b hb).toLinearMap.baseChange ℂ) =
      b60c_F ((Family).fiber (select (point b hb)))) ∧
    ∃ mark : ∀ b hb, (H₀).fiber b ≃+ MarkedPlumbingSlitPrym.Homology markedRootPlumbingExponent he
      (MarkedPlumbingSlitPrym.chartPoint markedRootPlumbingExponent b hb),
      ∀ b hb,
        let t := MarkedPlumbingSlitPrym.chartPoint markedRootPlumbingExponent b hb
        let k := select (point b hb)
        let P := markedPrintedGeometricPrymFamily.factor k
        let D := markedPrintedGeometricPrymFamily.cover k
        let R := markedPlumbingTransportedPrymFamily markedRootPlumbingExponent he
        ∃ E : (R.cover t).C ≃ₜ D.C,
          (∀ z, D.map (E z) = (R.cover t).map z) ∧
          (∀ g x,
            retainedCoverPeriodMark (C := R.cover t) (D := D) E
              (curvePeriodLinearAction (R.cover t) g x) =
            curvePeriodAction D g
              (retainedCoverPeriodMark (C := R.cover t) (D := D) E x)) ∧
          (∀ l : (H₀).fiber b,
            retainedCoverPeriodMark (C := R.cover t) (D := D) E (mark b hb l) =
              ambient b hb (includePeriod b l)) ∧
          ∀ (x : b2b_dual ((H₀).fiber b)) (l : (H₀).fiber b),
            ∃ l' : P.lattice D,
              (l' : b3_periodLattice ℂ D.C) = ambient b hb (includePeriod b l) ∧
              P.h1 D (compare b hb x) l' = (R.factor t).h1 (R.cover t)
                (MarkedPlumbingSlitPrym.cmp markedRootPlumbingExponent he H₀ mark b hb x) (mark b hb l) := by
  exact ⟨MarkedFullBaseSlitFiltration.integralAssembly_preserves_slit_filtration
    covering monodromy walks h, retained_square_of_integrated_mark h he⟩

set_option maxHeartbeats 400000 in
public theorem actual_t1_slit_intersection_aux
    (b : boundary_punctured 17) (hb : ∀ j, 0 < (b.val j).re) (x y : (H₀).fiber b) :
    Q₀ b x y = (markedPrintedGeometricPrymFamily.factor (select (point b hb))).intersection
      (ambient b hb (includePeriod b x)) (ambient b hb (includePeriod b y)) := by
  let i := includePeriod b
  let k := select (point b hb)
  let D := markedPrintedGeometricPrymFamily.cover k
  let P := markedPrintedGeometricPrymFamily.factor k
  let eval (m : (L).fiber b ≃ₗ[ℤ] b3_periodLattice ℂ D.C) : ℤ :=
    P.intersection (m (i x)) (m (i y))
  have hslit : eval (MarkedFullBasePrymTransport.slitAmbientMark covering monodromy walks b hb) =
      Q₀ b x y :=
    MarkedFullBaseIntersection.fullBaseIntersectionSlit covering monodromy walks b hb (i x) (i y)
  exact hslit.symm.trans
    (congrArg eval (MarkedT1Ambient.slitAmbientMark_eq_integrated covering monodromy walks b hb))

#print axioms actual_t1_prym_lattice_aux
#print axioms actual_t1_slit_filtration_aux
#print axioms actual_t1_slit_intersection_aux

end HodgeLean.Foundations.Program.G34Native
