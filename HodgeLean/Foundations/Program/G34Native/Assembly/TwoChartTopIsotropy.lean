module

public import HodgeLean.Foundations.Program.G34Native.Assembly.TwoChartTopFrame
public import Mathlib.LinearAlgebra.BilinearForm.TensorProduct

/-! # FM-0.2 at Top's binders, frame half: the frame block `L(Block₁)` is isotropic

At the binders of `g34_actual_theoremA_of_premises`:

* `G34TwoChart.bilin_sub_one_sq_zero`: if `T` preserves a bilinear form `B` and `(T - 1)² = 0`,
  then `B ((T - 1) x) ((T - 1) y) = 0` for all `x, y`.
* `G34TwoChart.baseChange_bilin_sub_one_sq_zero`: the same after scalar extension, for every pair
  of vectors of `A ⊗ V` (so no conjugation-stability question arises: the complex-bilinear
  extension of `B` vanishes on `im (T - 1)_ℂ × im (T - 1)_ℂ`, and that image is stable under the
  conjugation of `ℂ ⊗[ℚ] V`, since `T - 1` is rational).
* `top_monodromy_isometry`: each coordinate monodromy `T_j` preserves the reference polarization
  `Q ref` (flatness of the polarized variation).
* `top_monodromy_image_isotropic`: `Q_ℂ ((T_j - 1)_ℂ a) ((T_j - 1)_ℂ b) = 0` for all `a, b`.
* `top_frame_block_isotropic`: from the rank lemma's monodromy binders,
  `Q_ℂ (L (M_j x)) (L (M_j y)) = 0` for every `j` and all `x, y : Ambient`, `L = leftEmbed`.
  For `j = 0` the image of `M_0` is `Block₁` (`X_0` invertible), so `L(Block₁)` is isotropic. -/

@[expose] public section

noncomputable section

open scoped BigOperators Matrix TensorProduct
open HodgeLean.Papers HodgeLean.RealDefs HodgeLean.Adapters

namespace HodgeLean.Foundations.Program.G34Native

open MarkedReferencePrymEndpoint (boundaryAnchor)
open MarkedReferenceMeridianGeometry (CompactLift atAnchor)

namespace G34TwoChart

variable {R V : Type*} [CommRing R] [AddCommGroup V] [Module R V]

/-- A square-zero perturbation of an isometry has isotropic image: if `B (T x) (T y) = B x y`
and `(T - 1)² = 0`, then `B ((T - 1) x) ((T - 1) y) = 0`.
Source: Schmid, Invent. Math. 22 (1973), §6 (the weight filtration of a nilpotent
infinitesimal isometry; citation not checked against the text); elementary. -/
theorem bilin_sub_one_sq_zero (B : LinearMap.BilinForm R V) (T : Module.End R V)
    (hT : ∀ x y, B (T x) (T y) = B x y) (hsq : (T - 1) ^ 2 = 0) (x y : V) :
    B ((T - 1) x) ((T - 1) y) = 0 := by
  obtain ⟨N, rfl⟩ : ∃ N : Module.End R V, T = 1 + N := ⟨T - 1, by abel⟩
  rw [add_sub_cancel_left] at hsq ⊢
  have key : ∀ x y, B (N x) y + B x (N y) + B (N x) (N y) = 0 := by
    intro x y
    have h := hT x y
    simp only [LinearMap.add_apply, Module.End.one_apply, map_add] at h
    linear_combination h
  have h2 : N (N y) = 0 := by
    have h := LinearMap.congr_fun hsq y
    rwa [pow_two, Module.End.mul_apply, LinearMap.zero_apply] at h
  have h3 := key x (N y)
  rwa [h2, map_zero, map_zero, add_zero, add_zero] at h3

/-- `bilin_sub_one_sq_zero` after scalar extension, for all vectors of `A ⊗[R] V`.
Source: `bilin_sub_one_sq_zero`, `LinearMap.BilinForm.baseChange_tmul`. -/
theorem baseChange_bilin_sub_one_sq_zero {A : Type*} [CommRing A] [Algebra R A]
    (B : LinearMap.BilinForm R V) (T : Module.End R V)
    (hT : ∀ x y, B (T x) (T y) = B x y) (hsq : (T - 1) ^ 2 = 0) (a b : A ⊗[R] V) :
    B.baseChange A ((T - 1).baseChange A a) ((T - 1).baseChange A b) = 0 := by
  induction a using TensorProduct.induction_on with
  | zero => rw [map_zero, map_zero, LinearMap.zero_apply]
  | tmul s u =>
    induction b using TensorProduct.induction_on with
    | zero => rw [map_zero, map_zero]
    | tmul t w =>
      rw [LinearMap.baseChange_tmul, LinearMap.baseChange_tmul,
        LinearMap.BilinForm.baseChange_tmul, bilin_sub_one_sq_zero B T hT hsq, zero_smul]
    | add b₁ b₂ h₁ h₂ => rw [map_add, map_add, h₁, h₂, add_zero]
  | add a₁ a₂ h₁ h₂ => rw [map_add, map_add, LinearMap.add_apply, h₁, h₂, add_zero]

end G34TwoChart

local notation "Ambient" => (Fin 4 ⊕ Fin 4 → ℂ)
set_option hygiene false in
local notation "D" => MarkedPhiPoweredTransportSplit.rootData slitPin.data
set_option hygiene false in
local notation "ref" => boundaryAnchor (MarkedPhiPoweredTransportSplit.rootData slitPin.data)
local notation "H" => MarkedFullBasePrymTransport.periods
  MarkedFullBaseGlobalSheet.global_projection_isCoveringMap
  MarkedCompactTotal.printed_fibre_monodromy_agreement_actual
  (printedCommonWindow_hasWalks MarkedFullBaseGlobalSheet.global_projection_isCoveringMap
    MarkedCompactTotal.printed_fibre_monodromy_agreement_actual)
local notation "Cover" => MarkedCompactTotal.printedCommonWindowFamily
  MarkedFullBaseGlobalSheet.global_projection_isCoveringMap
  MarkedCompactTotal.printed_fibre_monodromy_agreement_actual
local notation "hCover" => MarkedActualPoweredBraid.actual_printed_configuration_covering
set_option hygiene false in
local notation "hr" => slitPin.radius_eq
set_option hygiene false in
local notation "href" => slitPin.anchor_eq
set_option quotPrecheck false in
local notation "loop(" j ")" => Path.Homotopic.Quotient.mk (boundary_loop (fun _ ↦ (D).reference) j)
set_option quotPrecheck false in
local notation "T(" j ")" => (boundary_monodromy (D).variation (fun _ ↦ (D).reference) j).toLinearMap
local notation "M(" j ")" => g34b_Mlog hp_embed 1 (fun _ : Fin 17 ↦ markedRootPlumbingCenterOrder) j

namespace G34TwoChartTop

variable (slitPin : G34SlitComparisonPin)

set_option maxHeartbeats 400000 in
/-- Each coordinate monodromy preserves the reference polarization.
Source: `d1_PolarizedVHS.flat`, `boundary_monodromy` (a transport around `boundary_loop`). -/
theorem top_monodromy_isometry (j : Fin 17) (x y : (D).variation.L.fiber ref) :
    (D).variation.Q ref (T(j) x) (T(j) y) = (D).variation.Q ref x y :=
  (D).variation.flat _ _ _ x y

variable (curvePin : G34CurvePeriodMarkPin slitPin)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 400000 in
/-- The image of `(T_j - 1)_ℂ` is isotropic for the complex-bilinear extension of the reference
polarization, from the square-zero return of the rank lemma's monodromy binders.
Source: `g34_retained_signed_actual_log` (first half), `top_monodromy_isometry`,
`G34TwoChart.baseChange_bilin_sub_one_sq_zero`. -/
theorem top_monodromy_image_isotropic
    (appendixPin : G34PhiAppendixCellPin slitPin curvePin)
    (winding : FundamentalGroup _ (marked_plumbing_configuration marked_plumbing_basepoint) →*
      Multiplicative (Fin 17 → ℚ))
    (hWinding : ∀ j : Fin 17, winding (markedPhiPositiveBraid j) = Multiplicative.ofAdd (Pi.single j 1))
    (hdual : ∀ j x, (g34_phi_actual_reference_dual slitPin) (boundary_monodromy (D).variation (fun _ ↦ (D).reference) j x) =
      (b2b_dualLocalSystem H).transport (FundamentalGroup.toPath
        (FundamentalGroup.fromPath (loop(j)))) ((g34_phi_actual_reference_dual slitPin) x))
    (hperiod : ∀ (j : Fin 17) (lift : CompactLift Cover hCover j) l,
      curvePin.mark
        (atAnchor D hr href lift).val (atAnchor D hr href lift).property ((g34_phi_actual_reference_lattice_mark slitPin) l) =
      (g34_phi_actual_reference_lattice_mark slitPin) (((H).transport (FundamentalGroup.toPath
        (FundamentalGroup.fromPath (loop(j))))).symm l))
    (hframe_compat_scalarExtension : ∀ j,
      (∀ x, appendixPin.marking (boundary_monodromy (D).variation (fun _ ↦ (D).reference) j x) =
        appendixPin.marking x + ((-(markedRootPlumbingCenterOrder : ℤ) : ℤ) : ParabolicK) •
          Matrix.toLin' (g34b_N j) (appendixPin.marking x)) →
      (T(j)).baseChange ℂ ∘ₗ appendixPin.leftEmbed = appendixPin.leftEmbed ∘ₗ (1 - Matrix.toLin' M(j)))
    (j : Fin 17) (a b : ℂ ⊗[ℚ] (D).variation.L.fiber ref) :
    ((D).variation.Q ref).baseChange ℂ ((T(j) - 1).baseChange ℂ a) ((T(j) - 1).baseChange ℂ b) = 0 :=
  G34TwoChart.baseChange_bilin_sub_one_sq_zero _ _ (top_monodromy_isometry slitPin j)
    (g34_retained_signed_actual_log slitPin curvePin appendixPin winding hWinding hdual hperiod
      hframe_compat_scalarExtension j).1 a b

set_option maxRecDepth 4096 in
set_option maxHeartbeats 400000 in
/-- **FM-0.2, frame half, at Top's binders.** For every coordinate `j`, the left embedding
carries the image of `M_j` to a subspace on which the complex-bilinear extension of the
reference polarization vanishes: `Q_ℂ (L (M_j x)) (L (M_j y)) = 0`. Since
`L (M_j x) = (T_j - 1)_ℂ (-(L x))` and `T_j - 1` is rational, the Hermitian form
`Q_ℂ (conj ·, ·)` vanishes there too. With `j = 0` (`X_0` invertible) this is the isotropy of
`L(Block₁)`.
Source: `hframe_compat_scalarExtension` with its antecedent from
`g34_phi_reference_rational_return`; `top_monodromy_image_isotropic`. -/
theorem top_frame_block_isotropic
    (appendixPin : G34PhiAppendixCellPin slitPin curvePin)
    (winding : FundamentalGroup _ (marked_plumbing_configuration marked_plumbing_basepoint) →*
      Multiplicative (Fin 17 → ℚ))
    (hWinding : ∀ j : Fin 17, winding (markedPhiPositiveBraid j) = Multiplicative.ofAdd (Pi.single j 1))
    (hdual : ∀ j x, (g34_phi_actual_reference_dual slitPin) (boundary_monodromy (D).variation (fun _ ↦ (D).reference) j x) =
      (b2b_dualLocalSystem H).transport (FundamentalGroup.toPath
        (FundamentalGroup.fromPath (loop(j)))) ((g34_phi_actual_reference_dual slitPin) x))
    (hperiod : ∀ (j : Fin 17) (lift : CompactLift Cover hCover j) l,
      curvePin.mark
        (atAnchor D hr href lift).val (atAnchor D hr href lift).property ((g34_phi_actual_reference_lattice_mark slitPin) l) =
      (g34_phi_actual_reference_lattice_mark slitPin) (((H).transport (FundamentalGroup.toPath
        (FundamentalGroup.fromPath (loop(j))))).symm l))
    (hframe_compat_scalarExtension : ∀ j,
      (∀ x, appendixPin.marking (boundary_monodromy (D).variation (fun _ ↦ (D).reference) j x) =
        appendixPin.marking x + ((-(markedRootPlumbingCenterOrder : ℤ) : ℤ) : ParabolicK) •
          Matrix.toLin' (g34b_N j) (appendixPin.marking x)) →
      (T(j)).baseChange ℂ ∘ₗ appendixPin.leftEmbed = appendixPin.leftEmbed ∘ₗ (1 - Matrix.toLin' M(j)))
    (j : Fin 17) (x y : Ambient) :
    ((D).variation.Q ref).baseChange ℂ (appendixPin.leftEmbed (Matrix.toLin' M(j) x))
      (appendixPin.leftEmbed (Matrix.toLin' M(j) y)) = 0 := by
  have hRational := g34_phi_reference_rational_return slitPin curvePin appendixPin winding
    hWinding hdual hperiod
  let L' : Ambient →ₗ[ℂ] ℂ ⊗[ℚ] (D).variation.L.fiber ref := appendixPin.leftEmbed
  have hL : ∀ z : Ambient, L' (Matrix.toLin' M(j) z) = (T(j) - 1).baseChange ℂ (-(L' z)) := by
    intro z
    have h : (T(j)).baseChange ℂ (L' z) = L' (z - Matrix.toLin' M(j) z) :=
      LinearMap.congr_fun (hframe_compat_scalarExtension j (hRational j)) z
    have e : (T(j) - 1).baseChange ℂ (-(L' z)) = (T(j)).baseChange ℂ (-(L' z)) - -(L' z) := by
      rw [LinearMap.baseChange_sub, LinearMap.baseChange_one]
      rfl
    rw [e, map_neg, h, map_sub]
    abel
  show ((D).variation.Q ref).baseChange ℂ (L' (Matrix.toLin' M(j) x)) (L' (Matrix.toLin' M(j) y)) = 0
  rw [hL x, hL y]
  exact top_monodromy_image_isotropic slitPin curvePin appendixPin winding hWinding hdual hperiod
    hframe_compat_scalarExtension j _ _

#print axioms G34TwoChart.bilin_sub_one_sq_zero
#print axioms G34TwoChart.baseChange_bilin_sub_one_sq_zero
#print axioms top_monodromy_isometry
#print axioms top_monodromy_image_isotropic
#print axioms top_frame_block_isotropic

end G34TwoChartTop

end HodgeLean.Foundations.Program.G34Native
