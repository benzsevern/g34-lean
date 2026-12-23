module
-- shake: keep-all

public import HodgeLean.Foundations.Program.G34Native.MarkedRelativePrym
public import HodgeLean.Foundations.Program.G34Native.RelativePrymVHSComparison
public import HodgeLean.Foundations.Program.G34Native.PrintedQuadraticSupport

import Lean.Util.CollectAxioms

noncomputable section
open HodgeLean.Papers HodgeLean.RealDefs HodgeLean.Adapters
open scoped BigOperators CategoryTheory.MonObj UpperHalfPlane TensorProduct

namespace HodgeLean.Foundations.Program.G34Native

local notation "Family" => markedPrintedGeometricPrymFamily.toPrymFamily
local notation "Cover" => markedPrintedGeometricPrymFamily.cover
local notation "Factor" => markedPrintedGeometricPrymFamily.factor

set_option maxHeartbeats 400000 in
public theorem scaled_punctured_positiveSlit_chart_aux
    {n : ℕ} (W : TopologicalSpace.Opens (Fin n → ℂ)) (hW0 : (0 : Fin n → ℂ) ∈ W) :
    ∃ r : ℝ, 0 < r ∧
      (∀ b : boundary_punctured n, (∀ k, 0 < (b.val k).re) →
        (fun k ↦ (r : ℂ) * b.val k) ∈
          ((W ⊓ boundary_positiveSlit n : TopologicalSpace.Opens (Fin n → ℂ)) :
            Set (Fin n → ℂ))) ∧
      ∃ reference : ℍ, ∀ k, 0 < ((boundary_cover n (fun _ ↦ reference)).val k).re := by
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp W.isOpen 0 hW0
  let r := min ε 1
  have hr : 0 < r := lt_min hε zero_lt_one
  refine ⟨r, hr, ?_, ⟨⟨Complex.I, by simp only [Complex.I_im, zero_lt_one]⟩, ?_⟩⟩
  · intro b hb
    change (fun k ↦ (r : ℂ) * b.val k) ∈ (W : Set (Fin n → ℂ)) ∧
      ∀ k, 0 < ((r : ℂ) * b.val k).re
    constructor
    · apply hball
      rw [Metric.mem_ball, dist_zero_right, pi_norm_lt_iff hε]
      intro k
      have hk : ‖b.val k‖ < 1 := (b.property k).2
      change ‖(r : ℂ) * b.val k‖ < ε
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hr]
      exact (mul_lt_of_lt_one_right hr hk).trans_le (min_le_left ε 1)
    · intro k
      simpa only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
        using mul_pos hr (hb k)
  · intro k
    change 0 < (Complex.exp (2 * Real.pi * Complex.I * Complex.I / (1 : ℝ))).re
    have hexp : 2 * (Real.pi : ℂ) * Complex.I * Complex.I / (1 : ℝ) =
        ((-2 * Real.pi : ℝ) : ℂ) := by
      push_cast
      rw [div_one, mul_assoc (2 * (Real.pi : ℂ)), Complex.I_mul_I]
      ring
    rw [hexp, ← Complex.ofReal_exp, Complex.ofReal_re]
    exact Real.exp_pos _

set_option maxHeartbeats 400000 in
public theorem marked_period_operators_of_flat_action_aux
    {W : TopologicalSpace.Opens (Fin 17 → ℂ)}
    (s : marked_smoothing_domain W → PrintedCoverIndex)
    (r : ℝ)
    (hmem : ∀ b : boundary_punctured 17, (∀ k, 0 < (b.val k).re) →
      (fun k ↦ (r : ℂ) * b.val k) ∈ (marked_smoothing_domain W : Set (Fin 17 → ℂ)))
    (L : b2_LatticeLocalSystem (boundary_punctured 17))
    (ambient : ∀ b hb, L.fiber b ≃ₗ[ℤ] b3_periodLattice ℂ
      (Cover (s ⟨_, hmem b hb⟩)).C)
    (ρ : ∀ b, PrintedReflectionGroup →* Module.End ℤ (L.fiber b))
    (hflat : ∀ {b c} (path : Path.Homotopic.Quotient b c) g (x : L.fiber b),
      L.transport path (ρ b g x) = ρ c g (L.transport path x))
    (hequiv : ∀ b hb g x, ambient b hb (ρ b g x) =
      curvePeriodAction (Cover (s ⟨_, hmem b hb⟩)) g (ambient b hb x)) :
    ∃ a j : ∀ b, Module.End ℤ (L.fiber b),
      (∀ {b c} (path : Path.Homotopic.Quotient b c) (x : L.fiber b),
        L.transport path (a b x) = a c (L.transport path x)) ∧
      (∀ {b c} (path : Path.Homotopic.Quotient b c) (x : L.fiber b),
        L.transport path (j b x) = j c (L.transport path x)) ∧
      (∀ b x, a b (j b x) = j b (a b x)) ∧
      (∀ b hb x, ambient b hb (a b x) =
        b4_groupEnd ℂ (Factor (s ⟨_, hmem b hb⟩)).coefficient (ambient b hb x)) ∧
      (∀ b hb x, ambient b hb (j b x) =
        b4_groupEnd ℂ (Factor (s ⟨_, hmem b hb⟩)).quadratic_coefficient (ambient b hb x)) := by
  classical
  let action (coeff : PrintedReflectionGroup → ℤ) (b : boundary_punctured 17) :
      Module.End ℤ (L.fiber b) := ∑ g, coeff g • ρ b g
  have transport_sum (coeff : PrintedReflectionGroup → ℤ) {b c : boundary_punctured 17}
      (path : Path.Homotopic.Quotient b c) (x : L.fiber b) :
      L.transport path (action coeff b x) = action coeff c (L.transport path x) := by
    simp only [action, LinearMap.sum_apply, LinearMap.smul_apply, map_sum, map_zsmul, hflat]
  have compare_sum (coeff : PrintedReflectionGroup → ℤ) (b : boundary_punctured 17)
      (hb : ∀ k, 0 < (b.val k).re) (x : L.fiber b) :
      ambient b hb (action coeff b x) = b4_groupEnd ℂ coeff (ambient b hb x) := by
    simp only [action, LinearMap.sum_apply, LinearMap.smul_apply, map_sum, map_zsmul,
      hequiv, b4_groupEnd, AddMonoidHom.finsetSum_apply, AddMonoidHom.zsmul_apply]
    rfl
  have commute_sum (coeff : PrintedReflectionGroup → ℤ) (b : boundary_punctured 17)
      (z : PrintedReflectionGroup) (hz : ∀ g, z * g = g * z) (x : L.fiber b) :
      action coeff b (ρ b z x) = ρ b z (action coeff b x) := by
    simp only [action, LinearMap.sum_apply, LinearMap.smul_apply, map_sum, map_zsmul]
    apply Finset.sum_congr rfl
    intro g _
    apply congrArg (fun y : L.fiber b ↦ coeff g • y)
    change (ρ b g * ρ b z) x = (ρ b z * ρ b g) x
    rw [← map_mul, ← map_mul, hz g]
  have quadratic (b : boundary_punctured 17) :
      action printedQuadraticCoefficient b =
        ρ b printedQuadraticScalar - ρ b printedQuadraticScalar⁻¹ := by
    simp only [action, printedQuadraticCoefficient, sub_smul, Finset.sum_sub_distrib,
      ite_smul, one_smul, zero_smul, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  refine ⟨action printedPrimitiveCoefficient, action printedQuadraticCoefficient,
    transport_sum _, transport_sum _, ?_, compare_sum _, compare_sum _⟩
  intro b x
  rw [quadratic, LinearMap.sub_apply, map_sub, LinearMap.sub_apply,
    commute_sum _ b _ printedQuadraticScalar_central,
    commute_sum _ b _ (fun g ↦
      (show Commute printedQuadraticScalar g from printedQuadraticScalar_central g).inv_left)]

set_option maxHeartbeats 400000 in
public theorem selectedFactor_vhs_comparisons_aux
    {W : TopologicalSpace.Opens (Fin 17 → ℂ)}
    (s : marked_smoothing_domain W → PrintedCoverIndex)
    (r : ℝ)
    (hmem : ∀ b : boundary_punctured 17, (∀ k, 0 < (b.val k).re) →
      (fun k ↦ (r : ℂ) * b.val k) ∈ (marked_smoothing_domain W : Set (Fin 17 → ℂ)))
    (H : b2_LatticeLocalSystem (boundary_punctured 17))
    (F : ∀ b, Submodule ℂ (H.cFiber b))
    (Q : ∀ b, LinearMap.BilinForm ℤ (H.fiber b))
    (h : b2_IsPolarizedTorusFamily (Fin 17 → ℂ) H F Q)
    (e : ∀ b hb, H.fiber b ≃+
      (Factor (s ⟨_, hmem b hb⟩)).lattice (Cover (s ⟨_, hmem b hb⟩)))
    (hFpull : ∀ b hb,
      let k := s ⟨_, hmem b hb⟩
      F b = ((Factor k).filtration (Cover k)).comap (b2_cplxMap (e b hb).toAddMonoidHom))
    (hQpull : ∀ b hb,
      let k := s ⟨_, hmem b hb⟩
      Q b = (projectorQ (b4_groupEnd ℂ (C := (Cover k).C) (Factor k).coefficient)
        (Factor k).denominator (Factor k).intersection).compl₁₂
          (e b hb).toIntLinearEquiv.toLinearMap (e b hb).toIntLinearEquiv.toLinearMap)
    (compare : ∀ b hb, b2b_dual (H.fiber b) ≃ₗ[ℚ]
      HQ ((Family).fiber (s ⟨_, hmem b hb⟩)).X 1)
    (hperiod : ∀ b hb x l,
      let k := s ⟨_, hmem b hb⟩
      (Factor k).h1 (Cover k) (compare b hb x) (e b hb l) = x l) :
    let V := b2b_vhs (Fin 17 → ℂ) H F Q h
    (∀ b hb, (V.F 1 b).map ((compare b hb).toLinearMap.baseChange ℂ) =
      b60c_F ((Family).fiber (s ⟨_, hmem b hb⟩))) ∧
    (∀ b hb x y,
      let k := s ⟨_, hmem b hb⟩
      V.Q b x y =
        polarizationForm (torusCohomology_cupProductOf ((Family).fiber k).X)
          ((Family).nondegenerate k) (compare b hb x) (compare b hb y)) := by
  intro V
  have pointwise (b : boundary_punctured 17) (hb : ∀ k, 0 < (b.val k).re) :
      let k := s ⟨_, hmem b hb⟩
      ((V.F 1 b).map ((compare b hb).toLinearMap.baseChange ℂ) = b60c_F ((Family).fiber k)) ∧
      (∀ x y, V.Q b x y =
        polarizationForm (torusCohomology_cupProductOf ((Family).fiber k).X)
          ((Family).nondegenerate k) (compare b hb x) (compare b hb y)) := by
    intro k
    let C := Cover k
    let B := Factor k
    letI : Module.Finite ℤ (b3_periodLattice ℂ C.C) := b3_periodLattice_finite (Module.finrank_self ℂ)
    letI : Module.Free ℤ (b3_periodLattice ℂ C.C) := b3_periodLattice_free
    letI : Module.Finite ℤ (B.lattice C) :=
      Module.Finite.of_injective (B.lattice C).subtype Subtype.val_injective
    letI : Module.Free ℤ (B.lattice C) :=
      Module.Free.of_basis (Submodule.basisOfPid (Module.Free.chooseBasis ℤ (b3_periodLattice ℂ C.C))
        (B.lattice C)).2
    let p := b4_groupEnd ℂ (C := C.C) B.coefficient
    let R := projectorQ p B.denominator B.intersection
    let hF := projectorWeightOne p B.denominator B.projector_sq B.denominator_ne_zero
      (b3_periodF ℂ C.C) (b3_isWeightOne (Module.finrank_self ℂ))
      (b4_groupEnd_periodF C.holomorphic_action B.coefficient)
    let hQ := projectorRiemann p B.denominator (b3_periodF ℂ C.C) B.intersection
      (b3_intersectionForm_isRiemannForm (Module.finrank_self ℂ) B.intersection B.intersection_spec)
    constructor
    · change (b2b_filtration (H.fiber b) (F b) 1).map ((compare b hb).toLinearMap.baseChange ℂ) = _
      rw [b2bpol_filtration_one, hFpull b hb]
      exact sixfold_markedHodgeOne (B.filtration C) hF R hQ (B.operator C)
        (B.operator_sq C) (B.operator_preserves C) (e b hb) (compare b hb) (hperiod b hb)
    · intro x y
      change b2b_dualForm (H.fiber b) (Q b) x y = _
      rw [hQpull b hb]
      exact sixfold_markedDualForm (B.filtration C) hF R hQ (B.operator C)
        (B.operator_sq C) (B.operator_preserves C) (e b hb) (compare b hb) (hperiod b hb) x y
  exact ⟨fun b hb ↦ (pointwise b hb).1, fun b hb ↦ (pointwise b hb).2⟩

open Lean in
run_cmd do
  let allowed : List Name := [``propext, ``Classical.choice, ``Quot.sound]
  for theoremName in [``scaled_punctured_positiveSlit_chart_aux,
      ``marked_period_operators_of_flat_action_aux, ``selectedFactor_vhs_comparisons_aux] do
    for dependency in ← collectAxioms theoremName do
      unless allowed.contains dependency do
        throwError "{theoremName}: forbidden dependency {dependency}"

end HodgeLean.Foundations.Program.G34Native
