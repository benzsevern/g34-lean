module
-- shake: keep-all

public import HodgeLean.Foundations.Program.G34Native.MarkedT1PeriodDataProofs

/-! Implication from ambient holomorphicity and crossing-sign preservation to
the polarized saturated Prym periods, with filtration and pairing comparisons
on the positive slit. -/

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
local notation "reference" => (boundary_cover 17 (fun _ ↦ markedRootPlumbingReference))
local notation "Family" => markedPrintedGeometricPrymFamily.toPrymFamily

set_option maxHeartbeats 400000 in
/-- Apply the marked lattice consumer with the integrated compact-curve marking.
Identify its output with the canonical saturated periods carrying the restricted
filtration and form, using the same selected Prym period marking.
Source: Weil classes on abelian sixfolds and eightfolds of Weil type for ℚ(√−3), G34 v1.5, §3.2, Definition 3.2 and Lemma 3.3 for the projector and polarization context (checked against source); `marked_relative_prym_lattice` for the integral construction. -/
public theorem actual_t1_prym_lattice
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
  actual_t1_prym_lattice_aux hhol hcross

set_option maxHeartbeats 400000 in
example
    (hhol : (L).IsHolomorphicSubbundle (Fin 17 → ℂ) (CommonPrymVariation.filtration fullBaseIndex))
    (hcross : MarkedFullBaseIntersection.PreservesCrossingSigns covering monodromy walks) :
    b2_IsPolarizedTorusFamily (Fin 17 → ℂ) H₀ F₀ Q₀ := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, h⟩ := actual_t1_prym_lattice hhol hcross
  exact h

#print axioms actual_t1_prym_lattice

set_option maxHeartbeats 400000 in
/-- Read the weight-one filtration in the printed Prym cohomology using the comparison
that evaluates in the retained period coordinates.
Source: Weil classes on abelian sixfolds and eightfolds of Weil type for ℚ(√−3), G34 v1.5, §8.1, Lemmas 8.1–8.2 and Appendix A for the family and base-change context (checked against source), and `integralAssembly_preserves_slit_filtration` and `compare_in_retained_period_coordinates` for the filtration equality and retained square. -/
public theorem actual_t1_slit_filtration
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
                (MarkedPlumbingSlitPrym.cmp markedRootPlumbingExponent he H₀ mark b hb x) (mark b hb l) :=
  actual_t1_slit_filtration_aux h he

set_option maxHeartbeats 400000 in
/-- Supply the positive exponents of the printed plumbing family to the slit comparison.
Source: Weil classes on abelian sixfolds and eightfolds of Weil type for ℚ(√−3), G34 v1.5, §8.1, Lemmas 8.1–8.2 and Appendix A for the powered family (checked against source). -/
public theorem actual_t1_slit_filtration_actual
    (h : b2_IsPolarizedTorusFamily (Fin 17 → ℂ) H₀ F₀ Q₀) :
    let he := marked_root_transported_exponent_pos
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
                (MarkedPlumbingSlitPrym.cmp markedRootPlumbingExponent he H₀ mark b hb x) (mark b hb l) :=
  actual_t1_slit_filtration h marked_root_transported_exponent_pos

#print axioms actual_t1_slit_filtration_actual

set_option maxHeartbeats 400000 in
example (h : b2_IsPolarizedTorusFamily (Fin 17 → ℂ) H₀ F₀ Q₀) :
    let hb := marked_root_plumbing_reference_pos
    let V := b2b_vhs (Fin 17 → ℂ) H₀ F₀ Q₀ h
    let compare := (MarkedFullBasePrymTransport.integralAssembly covering monodromy walks h).choose
    (V.F 1 reference).map ((compare reference hb).toLinearMap.baseChange ℂ) =
      b60c_F ((Family).fiber (select (point reference hb))) :=
  (actual_t1_slit_filtration h marked_root_transported_exponent_pos).1
    reference marked_root_plumbing_reference_pos

#print axioms actual_t1_slit_filtration

set_option maxHeartbeats 400000 in
/-- Read the restricted intersection pairing in the integrated slit marking.
Source: Weil classes on abelian sixfolds and eightfolds of Weil type for ℚ(√−3), G34 v1.5, §3.2, Definition 3.2 and Lemma 3.3 for the projector and polarization context (checked against source). The integral comparison uses `fullBaseIntersectionSlit` and `slitAmbientMark_eq_integrated`. -/
public theorem actual_t1_slit_intersection
    (b : boundary_punctured 17) (hb : ∀ j, 0 < (b.val j).re) (x y : (H₀).fiber b) :
    Q₀ b x y = (markedPrintedGeometricPrymFamily.factor (select (point b hb))).intersection
      (ambient b hb (includePeriod b x)) (ambient b hb (includePeriod b y)) :=
  actual_t1_slit_intersection_aux b hb x y

set_option maxHeartbeats 400000 in
/-- Compare the two intersection forms on the actual reference saturation.
Source: Weil classes on abelian sixfolds and eightfolds of Weil type for ℚ(√−3), G34 v1.5, §3.2, Definition 3.2 and Lemma 3.3 for projector and polarization context (checked against source). The integral identity is the positive reference instance of `actual_t1_slit_intersection`. -/
public theorem actual_t1_slit_intersection_reference (x y : (H₀).fiber reference) :
    let hb := marked_root_plumbing_reference_pos
    Q₀ reference x y = (markedPrintedGeometricPrymFamily.factor (select (point reference hb))).intersection
      (ambient reference hb (includePeriod reference x)) (ambient reference hb (includePeriod reference y)) :=
  actual_t1_slit_intersection reference marked_root_plumbing_reference_pos x y

#print axioms actual_t1_slit_intersection
#print axioms actual_t1_slit_intersection_reference

end HodgeLean.Foundations.Program.G34Native
