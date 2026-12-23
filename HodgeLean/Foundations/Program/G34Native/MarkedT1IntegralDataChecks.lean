module
-- shake: keep-all

public import HodgeLean.Foundations.Program.G34Native.MarkedT1IntegralData
import HodgeLean.Foundations.Program.G34Native.MarkedT1PeriodDataChecks
import HodgeLean.Foundations.Program.RelativeTorusVHSPol
import all HodgeLean.Foundations.Program.RelativeTorusVHS
import HodgeLean.Foundations.Program.G34Native.FactorCurvePairingRows
import HodgeLean.Foundations.Program.G34Native.RelativePrymPeriodsH1
import HodgeLean.Foundations.Program.WeilPeriod.WeilMemberHodgeDimensions

noncomputable section

open HodgeLean.Foundations.Program HodgeLean.RealDefs HodgeLean.Adapters
open scoped TensorProduct
namespace HodgeLean.Foundations.Program.G34Native

open MarkedCompactTotal (printed_fibre_monodromy_agreement_actual)
open MarkedFullBaseGlobalSheet (global_projection_isCoveringMap)
open MarkedPrintedUnitSlit (point select)

local notation "covering" => global_projection_isCoveringMap
local notation "monodromy" => printed_fibre_monodromy_agreement_actual
local notation "walks" => (printedCommonWindow_hasWalks covering monodromy)
local notation "H₀" => (MarkedFullBasePrymTransport.periods covering monodromy walks)
local notation "F₀" => (MarkedFullBasePrymTransport.filtration covering monodromy walks)
local notation "Q₀" => (MarkedFullBasePrymTransport.form covering monodromy walks)
local notation "Family" => markedPrintedGeometricPrymFamily.toPrymFamily
local notation "reference" => MarkedFullBaseGlobalSheet.referenceParameter

open MarkedFullBaseSlitFiltration (factorPeriodMark)

set_option maxHeartbeats 400000 in
private theorem compare_flat_as_pairingColumn {G : Type} [Group G] [Fintype G] {r : ℕ}
    {L : Type} [AddCommGroup L] (C : GaloisCurveCover G r) (B : CurveFactorData C)
    (Q : LinearMap.BilinForm ℤ L) (m : L ≃+ B.lattice C)
    (compare : b2b_dual L ≃ₗ[ℚ] HQ (B.fiber C).X 1)
    (hQ : ∀ u v, Q u v = B.intersection (m u) (m v))
    (heval : ∀ x l, b63g4_periodEval (B.fiber C).X (factorPeriodMark C B (m l)) (compare x) = x l)
    (u : L) :
    compare (b2b_flat L Q ((1 : ℚ) ⊗ₜ[ℤ] u)) = B.pairingColumn C (m u) := by
  apply (B.h1 C).injective
  apply AddMonoidHom.ext
  intro v
  obtain ⟨l, rfl⟩ := m.surjective v
  let row := b2b_flat L Q ((1 : ℚ) ⊗ₜ[ℤ] u)
  have hflat : row l = (B.intersection (m u) (m l) : ℚ) := by
    change b2b_flat L Q ((1 : ℚ) ⊗ₜ[ℤ] u) l = _
    rw [b2bpol_flat_apply, LinearMap.BilinForm.baseChange_tmul]
    simp only [one_mul, zsmul_eq_mul, mul_one, hQ u l]
  exact (curveFactor_h1_eval_mark C B (compare row) (m l)).trans
    ((heval row l).trans (hflat.trans (B.pairingColumn_period C (m u) (m l)).symm))

private theorem scaled_pairing_value {V W : Type} [AddCommGroup V] [Module ℚ V]
    [AddCommGroup W] [Module ℚ W] (f : V ≃ₗ[ℚ] W) (P : LinearMap.BilinForm ℚ W)
    (c : ℚ) (x y : V) (a b : W) (hx : f x = a) (hy : f y = b) :
    P (f x) (f (c • y)) = c * P a b :=
  (congrArg (fun z ↦ P (f x) z) (f.map_smul c y)).trans
    (((P (f x)).map_smul c (f y)).trans
      (congrArg (fun z : ℚ ↦ c * z) (congrArg₂ (fun w z ↦ P w z) hx hy)))

set_option maxHeartbeats 400000 in
private theorem family_reference_signed {G : Type} [Group G] [Fintype G]
    {matrix : G →* Matrix (Fin 6) (Fin 6) ℂ} (D : GeometricPrymFamily G matrix) (k : D.S)
    {L : Type} [AddCommGroup L] (Q : LinearMap.BilinForm ℤ L)
    (m : L ≃+ (D.factor k).lattice (D.cover k))
    (mark : L ≃+ b2_abelianLattice (D.toPrymFamily.fiber k).X)
    (compare : b2b_dual L ≃ₗ[ℚ] HQ (D.toPrymFamily.fiber k).X 1)
    (hQ : Q ≠ 0) (hflat : Function.Bijective (b2b_flat L Q))
    (hpair : ∀ u v, Q u v = (D.factor k).intersection (m u) (m v))
    (hmark : ∀ l, mark l = factorPeriodMark (D.cover k) (D.factor k) (m l))
    (heval : ∀ x l, b63g4_periodEval (D.toPrymFamily.fiber k).X (mark l) (compare x) = x l) :
    ∃ x y : b2b_dual L, b2b_dualForm L Q x y = -2 ∧
      polarizationForm (torusCohomology_cupProductOf (D.toPrymFamily.fiber k).X)
        (D.toPrymFamily.nondegenerate k) (compare x) (compare y) = -2 := by
  classical
  let B := D.factor k
  let C := D.cover k
  have hp : ∃ u v : L, Q u v ≠ 0 := by
    by_contra! hz
    exact hQ (LinearMap.ext fun u ↦ LinearMap.ext fun v ↦ hz u v)
  obtain ⟨u, v, huv⟩ := hp
  let q : ℚ := Q u v
  have hq : q ≠ 0 := Int.cast_ne_zero.mpr huv
  let x := b2b_flat L Q ((1 : ℚ) ⊗ₜ[ℤ] u)
  let y := b2b_flat L Q ((1 : ℚ) ⊗ₜ[ℤ] v)
  have hperiod (w : b2b_dual L) (l : L) :
      b63g4_periodEval (B.fiber C).X (factorPeriodMark C B (m l)) (compare w) = w l :=
    (congrArg (fun z ↦ b63g4_periodEval (D.toPrymFamily.fiber k).X z (compare w))
      (hmark l).symm).trans (heval w l)
  have hcolumn := compare_flat_as_pairingColumn C B Q m compare hpair hperiod
  have hnormalize : (-2 : ℚ) * (q⁻¹ * q) = -2 := by
    rw [inv_mul_cancel₀ hq, mul_one]
  refine ⟨x, (-2 * q⁻¹) • y, ?_, ?_⟩
  · change b2b_dualForm L Q x ((-2 * q⁻¹) • y) = -2
    rw [LinearMap.map_smul]
    change (-2 * q⁻¹) * b2b_dualForm L Q
      (b2b_flat L Q ((1 : ℚ) ⊗ₜ[ℤ] u)) (b2b_flat L Q ((1 : ℚ) ⊗ₜ[ℤ] v)) = -2
    rw [b2bpol_dualForm_flat L Q hflat, LinearMap.BilinForm.baseChange_tmul]
    simpa only [one_mul, zsmul_eq_mul, mul_one, q, mul_assoc] using hnormalize
  · let P := polarizationForm (η := (B.fiber C).pol)
        (torusCohomology_cupProductOf (B.fiber C).X) (B.nondegenerate C)
    change P (compare x) (compare ((-2 * q⁻¹) • y)) = -2
    refine (scaled_pairing_value compare P (-2 * q⁻¹) x y
      (B.pairingColumn C (m u)) (B.pairingColumn C (m v)) (hcolumn u) (hcolumn v)).trans ?_
    change (-2 * q⁻¹) *
      polarizationForm (η := (B.fiber C).pol) (torusCohomology_cupProductOf (B.fiber C).X)
        (B.nondegenerate C) (B.pairingColumn C (m u)) (B.pairingColumn C (m v)) = -2
    rw [B.pairingColumn_polarization C]
    change (-2 * q⁻¹) * (B.intersection (m u) (m v) : ℚ) = -2
    rw [← hpair u v, mul_assoc]
    exact hnormalize

set_option maxHeartbeats 400000 in
/-- The chosen comparison gives the same signed value at the printed reference.
Source: Weil classes on abelian sixfolds and eightfolds of Weil type for ℚ(√−3), G34 v1.5, §3.2, Lemma 3.3 (checked against source). -/
public theorem actual_t1_integralData_hQ_reference_signed
    (h : b2_IsPolarizedTorusFamily (Fin 17 → ℂ) H₀ F₀ Q₀) :
    let hb := marked_root_plumbing_reference_pos
    let k := select (point reference hb)
    let compare := (MarkedFullBasePrymTransport.integralAssembly covering monodromy walks h).choose reference hb
    ∃ x y : b2b_dual ((H₀).fiber reference),
      (b2b_vhs (Fin 17 → ℂ) H₀ F₀ Q₀ h).Q reference x y = -2 ∧
        polarizationForm (torusCohomology_cupProductOf ((Family).fiber k).X)
          ((Family).nondegenerate k) (compare x) (compare y) = -2 := by
  classical
  let L := (H₀).fiber reference
  let Q := Q₀ reference
  let hb := marked_root_plumbing_reference_pos
  let k := select (point reference hb)
  let C := markedPrintedGeometricPrymFamily.cover k
  let B := markedPrintedGeometricPrymFamily.factor k
  obtain ⟨m, hcomp, hmark⟩ :=
    MarkedFullBaseSlitFiltration.slit_factor_marking covering monodromy walks reference hb
  have hval (w : L) :
      (m w).val = MarkedT1Ambient.actualSlitAmbientMark covering monodromy walks reference hb
        (MarkedFullBasePrymTransport.inclusion covering monodromy walks reference w) := by
    exact (DFunLike.congr_fun hcomp w).trans
      (DFunLike.congr_fun (MarkedT1Ambient.slitAmbientMark_eq_integrated covering monodromy walks reference hb)
        (MarkedFullBasePrymTransport.inclusion covering monodromy walks reference w))
  have hpair (w z : L) : Q w z = B.intersection (m w) (m z) := by
    change Q₀ reference w z = B.intersection (m w) (m z)
    exact (actual_t1_slit_intersection reference hb w z).trans
      (congrArg₂ (fun a b ↦ B.intersection a b) (hval w).symm (hval z).symm)
  exact family_reference_signed markedPrintedGeometricPrymFamily (select (point reference hb))
    Q m (MarkedFullBasePrymTransport.slitPrymMark covering monodromy walks reference hb)
    ((MarkedFullBasePrymTransport.integralAssembly covering monodromy walks h).choose reference hb)
    (t1_reference_zero_data_falsifier h).2
    (b2bpol_flat_bijective L Q
      (b2_riemannForm_nondegenerate _ _ (h.hodge reference) (h.polarized reference)))
    hpair hmark
    ((MarkedFullBasePrymTransport.integralAssembly covering monodromy walks h).choose_spec.1 reference hb)

set_option maxHeartbeats 400000 in
/-- Two characters on the actual reference have dual pairing −2.
Source: Weil classes on abelian sixfolds and eightfolds of Weil type for ℚ(√−3), G34 v1.5, §3.2, Lemma 3.3 (checked against source). -/
public theorem actual_t1_reference_dual_pair_signed
    (h : b2_IsPolarizedTorusFamily (Fin 17 → ℂ) H₀ F₀ Q₀) :
    ∃ x y : b2b_dual ((H₀).fiber reference),
      (b2b_vhs (Fin 17 → ℂ) H₀ F₀ Q₀ h).Q reference x y = -2 := by
  obtain ⟨x, y, hxy, _⟩ := actual_t1_integralData_hQ_reference_signed h
  exact ⟨x, y, hxy⟩

set_option maxHeartbeats 400000 in
/-- Substituting the zero source form fails the polarization comparison at the reference.
Source: Weil classes on abelian sixfolds and eightfolds of Weil type for ℚ(√−3), G34 v1.5, §3.2, Lemma 3.3 (checked against source). -/
public theorem actual_t1_integralData_hQ_reference_zero_falsifier
    (h : b2_IsPolarizedTorusFamily (Fin 17 → ℂ) H₀ F₀ Q₀) :
    let hb := marked_root_plumbing_reference_pos
    let k := select (point reference hb)
    let compare := (MarkedFullBasePrymTransport.integralAssembly covering monodromy walks h).choose reference hb
    ¬ ∀ x y : b2b_dual ((H₀).fiber reference),
      (0 : LinearMap.BilinForm ℚ (b2b_dual ((H₀).fiber reference))) x y =
        polarizationForm (torusCohomology_cupProductOf ((Family).fiber k).X)
          ((Family).nondegenerate k) (compare x) (compare y) := by
  intro hb k compare hz
  obtain ⟨x, y, _, hxy⟩ := actual_t1_integralData_hQ_reference_signed h
  apply (by decide : (0 : ℚ) ≠ -2)
  simpa only [LinearMap.zero_apply] using (hz x y).trans hxy

set_option maxHeartbeats 400000 in
/-- Substituting the zero source form fails the polarization comparison at the reference.
Source: Weil classes on abelian sixfolds and eightfolds of Weil type for ℚ(√−3), G34 v1.5, §3.2, Lemma 3.3 (checked against source). -/
public theorem actual_t1_integralData_hQ_actual_reference_zero_falsifier :
    let hb := marked_root_plumbing_reference_pos
    let k := select (point reference hb)
    let compare := (MarkedFullBasePrymTransport.integralAssembly covering monodromy walks actual_t1_polarized_family).choose reference hb
    ¬ ∀ x y : b2b_dual ((H₀).fiber reference),
      (0 : LinearMap.BilinForm ℚ (b2b_dual ((H₀).fiber reference))) x y =
        polarizationForm (torusCohomology_cupProductOf ((Family).fiber k).X)
          ((Family).nondegenerate k) (compare x) (compare y) :=
  actual_t1_integralData_hQ_reference_zero_falsifier actual_t1_polarized_family

set_option maxHeartbeats 400000 in
/-- The zero filtration fails the filtration comparison at the printed reference.
Source: Weil classes on abelian sixfolds and eightfolds of Weil type for ℚ(√−3), G34 v1.5, §3.2, Lemma 3.3 (checked against source). -/
public theorem actual_t1_integralData_hF_reference_zero_falsifier :
    let k := select (point reference marked_root_plumbing_reference_pos)
    (⊥ : Submodule ℂ _) ≠ b60c_F ((Family).fiber k) := by
  intro k hz
  let P := (Family).fiber k
  let := (torusCohomology_cupProductOf P.X).finite
  have hr := (weil_member_hodge_dimensions P (HodgeLean.Papers.g34h_fiber_polarized Family k)).1
  have hpos : 0 < Module.finrank ℂ (b60c_F P) := hr.symm ▸ (by decide : 0 < 2 * 4)
  have hzero : b60c_F P = ⊥ := hz.symm
  rw [hzero, finrank_bot] at hpos
  exact (Nat.lt_irrefl 0) hpos

set_option maxHeartbeats 400000 in
/-- Supply the two slit comparisons together to the full-base integral-data assembly.
Source: Weil classes on abelian sixfolds and eightfolds of Weil type for ℚ(√−3), G34 v1.5, §8.1, Lemmas 8.1–8.2 (checked against source). -/
public theorem actual_t1_integralData_consumer_radius (h : b2_IsPolarizedTorusFamily (Fin 17 → ℂ) H₀ F₀ Q₀) :
    (MarkedFullBasePrymTransport.integralData covering monodromy walks h
      (actual_t1_integralData_hF h) (actual_t1_integralData_hQ h)).val.radius =
      markedRootPlumbingRadius := by
  generalize MarkedFullBasePrymTransport.integralData covering monodromy walks h
    (actual_t1_integralData_hF h) (actual_t1_integralData_hQ h) = data
  exact data.property

set_option maxHeartbeats 400000 in
-- choice-def: private check witness; characterised by actualReferenceCharacters_signed below, used only by the checks in this file
private noncomputable def actualReferenceCharacters :
    b2b_dual ((H₀).fiber reference) × b2b_dual ((H₀).fiber reference) :=
  let signed := actual_t1_integralData_hQ_reference_signed actual_t1_polarized_family
  (signed.choose, signed.choose_spec.choose)

set_option maxHeartbeats 400000 in
/-- Both signed evaluations on the fixed reference characters.
Source: Weil classes on abelian sixfolds and eightfolds of Weil type for ℚ(√−3), G34 v1.5, §3.2, Lemma 3.3 (checked against source). -/
private theorem actualReferenceCharacters_signed :
    let hb := marked_root_plumbing_reference_pos
    let k := select (point reference hb)
    let compare := (MarkedFullBasePrymTransport.integralAssembly
      covering monodromy walks actual_t1_polarized_family).choose reference hb
    (b2b_vhs (Fin 17 → ℂ) H₀ F₀ Q₀ actual_t1_polarized_family).Q reference
        actualReferenceCharacters.1 actualReferenceCharacters.2 = -2 ∧
      polarizationForm (torusCohomology_cupProductOf ((Family).fiber k).X)
        ((Family).nondegenerate k)
        (compare actualReferenceCharacters.1) (compare actualReferenceCharacters.2) = -2 :=
  (actual_t1_integralData_hQ_reference_signed actual_t1_polarized_family).choose_spec.choose_spec

set_option maxHeartbeats 400000 in
/-- The closed dual polarization comparison supplies the actual integral-data binder.
Source: Weil classes on abelian sixfolds and eightfolds of Weil type for ℚ(√−3), G34 v1.5, §8.1, Lemmas 8.1–8.2 (checked against source). -/
public theorem actual_t1_integralData_actual_consumer_radius :
    (MarkedFullBasePrymTransport.integralData covering monodromy walks
      actual_t1_polarized_family (actual_t1_integralData_hF actual_t1_polarized_family)
      actual_t1_integralData_hQ_actual).val.radius = markedRootPlumbingRadius := by
  generalize MarkedFullBasePrymTransport.integralData covering monodromy walks
    actual_t1_polarized_family (actual_t1_integralData_hF actual_t1_polarized_family)
    actual_t1_integralData_hQ_actual = data
  exact data.property

set_option maxHeartbeats 400000 in
/-- The T1-10 ledger application accepts the actual rational dual polarization
comparison in the `hQ` argument. -/
public theorem g34_t1_10_at_matches_target :
    let atT1 := HodgeLean.Foundations.Program.G34Native.MarkedFullBasePrymTransport.integralData
      HodgeLean.Foundations.Program.G34Native.MarkedFullBaseGlobalSheet.global_projection_isCoveringMap
      HodgeLean.Foundations.Program.G34Native.MarkedCompactTotal.printed_fibre_monodromy_agreement_actual
      (HodgeLean.Foundations.Program.G34Native.printedCommonWindow_hasWalks
        HodgeLean.Foundations.Program.G34Native.MarkedFullBaseGlobalSheet.global_projection_isCoveringMap
        HodgeLean.Foundations.Program.G34Native.MarkedCompactTotal.printed_fibre_monodromy_agreement_actual)
      HodgeLean.Foundations.Program.G34Native.actual_t1_polarized_family
      (HodgeLean.Foundations.Program.G34Native.actual_t1_integralData_hF
        HodgeLean.Foundations.Program.G34Native.actual_t1_polarized_family)
    ∀ hQ, atT1 hQ = atT1 actual_t1_integralData_hQ_actual :=
  fun _ ↦ rfl

#print axioms actual_t1_integralData_hQ_actual
#print axioms g34_t1_10_at_matches_target

#print axioms actualReferenceCharacters_signed
#print axioms actual_t1_integralData_actual_consumer_radius
#print axioms actual_t1_integralData_consumer_radius
#print axioms actual_t1_integralData_hF_reference_zero_falsifier
#print axioms actual_t1_reference_dual_pair_signed
#print axioms actual_t1_integralData_hQ_reference_signed
#print axioms actual_t1_integralData_hQ_reference_zero_falsifier
#print axioms actual_t1_integralData_hQ_actual_reference_zero_falsifier

end HodgeLean.Foundations.Program.G34Native
