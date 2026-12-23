module
-- shake: keep-all

public import HodgeLean.Foundations.Program.G34Native.MarkedT1PeriodData

import HodgeLean.Foundations.Program.G34Native.RelativePrymVHSComparison
import all HodgeLean.Foundations.Program.RelativeTorusVHS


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
local notation "ambient" => (MarkedT1Ambient.actualSlitAmbientMark covering monodromy walks)
local notation "includePeriod" => (MarkedFullBasePrymTransport.inclusion covering monodromy walks)
local notation "Family" => markedPrintedGeometricPrymFamily.toPrymFamily

open MarkedFullBaseSlitFiltration (factorPeriodMark)

set_option maxHeartbeats 400000 in
private theorem factor_dual_of_period_evaluation {G : Type} [Group G] [Fintype G] {r : ℕ}
    {L : Type} [AddCommGroup L] (C : GaloisCurveCover G r) (B : CurveFactorData C)
    (Q : LinearMap.BilinForm ℤ L) (m : L ≃+ B.lattice C)
    (compare : b2b_dual L ≃ₗ[ℚ] HQ (B.fiber C).X 1)
    (hQ : ∀ u v, Q u v = B.intersection (m u) (m v))
    (hperiod : ∀ x l, b63g4_periodEval (B.fiber C).X (factorPeriodMark C B (m l)) (compare x) = x l) :
    ∀ x y, b2b_dualForm L Q x y =
      polarizationForm (η := (B.fiber C).pol) (torusCohomology_cupProductOf (B.fiber C).X)
        (B.nondegenerate C) (compare x) (compare y) := by
  letI : Module.Finite ℤ (b3_periodLattice ℂ C.C) := b3_periodLattice_finite (Module.finrank_self ℂ)
  letI : Module.Free ℤ (b3_periodLattice ℂ C.C) := b3_periodLattice_free
  letI : Module.Finite ℤ (B.lattice C) :=
    Module.Finite.of_injective (B.lattice C).subtype Subtype.val_injective
  letI : Module.Free ℤ (B.lattice C) :=
    Module.Free.of_basis
      (Submodule.basisOfPid (Module.Free.chooseBasis ℤ (b3_periodLattice ℂ C.C)) (B.lattice C)).2
  let a := b4_groupEnd ℂ (C := C.C) B.coefficient
  let R := projectorQ a B.denominator B.intersection
  let hF := projectorWeightOne a B.denominator B.projector_sq B.denominator_ne_zero
    (b3_periodF ℂ C.C) (b3_isWeightOne (Module.finrank_self ℂ))
    (b4_groupEnd_periodF C.holomorphic_action B.coefficient)
  let hR := projectorRiemann a B.denominator (b3_periodF ℂ C.C) B.intersection
    (b3_intersectionForm_isRiemannForm (Module.finrank_self ℂ) B.intersection B.intersection_spec)
  have hForm : Q = R.compl₁₂ m.toIntLinearEquiv.toLinearMap m.toIntLinearEquiv.toLinearMap :=
    LinearMap.ext fun u ↦ LinearMap.ext fun v ↦ hQ u v
  rw [hForm]
  exact sixfold_markedDualForm (B.filtration C) hF R hR (B.operator C)
    (B.operator_sq C) (B.operator_preserves C) m compare hperiod

set_option maxHeartbeats 400000 in
private theorem family_dual_of_mark {G : Type} [Group G] [Fintype G]
    {matrix : G →* Matrix (Fin 6) (Fin 6) ℂ} (D : GeometricPrymFamily G matrix) (k : D.S)
    {L : Type} [AddCommGroup L] (Q : LinearMap.BilinForm ℤ L)
    (m : L ≃+ (D.factor k).lattice (D.cover k))
    (mark : L ≃+ b2_abelianLattice (D.toPrymFamily.fiber k).X)
    (compare : b2b_dual L ≃ₗ[ℚ] HQ (D.toPrymFamily.fiber k).X 1)
    (hQ : ∀ u v, Q u v = (D.factor k).intersection (m u) (m v))
    (hmark : ∀ l, mark l = factorPeriodMark (D.cover k) (D.factor k) (m l))
    (heval : ∀ x l, b63g4_periodEval (D.toPrymFamily.fiber k).X (mark l) (compare x) = x l) :
    ∀ x y, b2b_dualForm L Q x y =
      polarizationForm (torusCohomology_cupProductOf (D.toPrymFamily.fiber k).X)
        (D.toPrymFamily.nondegenerate k) (compare x) (compare y) :=
  factor_dual_of_period_evaluation (D.cover k) (D.factor k) Q m compare hQ
    (fun x l ↦ (congrArg (fun z ↦ b63g4_periodEval (D.toPrymFamily.fiber k).X z (compare x))
      (hmark l).symm).trans (heval x l))

set_option maxHeartbeats 400000 in
public theorem actual_t1_slit_dual_polarization_of_intersection_aux
    (h : b2_IsPolarizedTorusFamily (Fin 17 → ℂ) H₀ F₀ Q₀)
    (b : boundary_punctured 17) (hb : ∀ j, 0 < (b.val j).re)
    (hIntersection : ∀ u v : (H₀).fiber b,
      Q₀ b u v = (markedPrintedGeometricPrymFamily.factor (select (point b hb))).intersection
        (ambient b hb (includePeriod b u)) (ambient b hb (includePeriod b v))) :
    let k := select (point b hb)
    let compare := (MarkedFullBasePrymTransport.integralAssembly covering monodromy walks h).choose b hb
    ∀ x y : b2b_dual ((H₀).fiber b),
      b2b_dualForm ((H₀).fiber b) (Q₀ b) x y =
        polarizationForm (torusCohomology_cupProductOf ((Family).fiber k).X) ((Family).nondegenerate k)
          (compare x) (compare y) := by
  obtain ⟨m, hcomp, hmark⟩ :=
    MarkedFullBaseSlitFiltration.slit_factor_marking covering monodromy walks b hb
  have hval (u : (H₀).fiber b) :
      (m u).val = ambient b hb (includePeriod b u) := by
    exact (DFunLike.congr_fun hcomp u).trans
      (DFunLike.congr_fun (MarkedT1Ambient.slitAmbientMark_eq_integrated covering monodromy walks b hb)
        (includePeriod b u))
  exact family_dual_of_mark markedPrintedGeometricPrymFamily (select (point b hb))
    (Q₀ b) m (MarkedFullBasePrymTransport.slitPrymMark covering monodromy walks b hb)
    ((MarkedFullBasePrymTransport.integralAssembly covering monodromy walks h).choose b hb)
    (fun u v ↦ (hIntersection u v).trans
      (congrArg₂ (fun a z ↦
        (markedPrintedGeometricPrymFamily.factor (select (point b hb))).intersection a z)
        (hval u).symm (hval v).symm)) hmark
    ((MarkedFullBasePrymTransport.integralAssembly covering monodromy walks h).choose_spec.1 b hb)

#print axioms actual_t1_slit_dual_polarization_of_intersection_aux

set_option maxHeartbeats 400000 in
public theorem actual_t1_integralData_hF_aux
    (h : b2_IsPolarizedTorusFamily (Fin 17 → ℂ) H₀ F₀ Q₀) :
    ∀ b hb, ((b2b_vhs (Fin 17 → ℂ) H₀ F₀ Q₀ h).F 1 b).map
        (((MarkedFullBasePrymTransport.integralAssembly covering monodromy walks h).choose b hb).toLinearMap.baseChange ℂ) =
      b60c_F ((Family).fiber (select (point b hb))) :=
  MarkedFullBaseSlitFiltration.integralAssembly_preserves_slit_filtration covering monodromy walks h

#print axioms actual_t1_integralData_hF_aux

set_option maxHeartbeats 400000 in
public theorem actual_t1_integralData_hQ_aux
    (h : b2_IsPolarizedTorusFamily (Fin 17 → ℂ) H₀ F₀ Q₀) :
    ∀ b hb x y,
      let k := select (point b hb)
      let compare := (MarkedFullBasePrymTransport.integralAssembly covering monodromy walks h).choose b hb
      (b2b_vhs (Fin 17 → ℂ) H₀ F₀ Q₀ h).Q b x y =
        polarizationForm (torusCohomology_cupProductOf ((Family).fiber k).X) ((Family).nondegenerate k)
          (compare x) (compare y) := by
  intro b hb
  exact actual_t1_slit_dual_polarization_of_intersection_aux h b hb
    (actual_t1_slit_intersection b hb)

#print axioms actual_t1_integralData_hQ_aux


end HodgeLean.Foundations.Program.G34Native
