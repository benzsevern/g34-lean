module

public import HodgeLean.Foundations.Program.G34Native.MarkedActualDiagonalProofs

/-! Implication from the printed Prym polarization and comparison to the reference
operator used in diagonal eigenspace comparisons. -/

@[expose] public section

noncomputable section

open CategoryTheory Filter Topology
open HodgeLean.Foundations.Program HodgeLean.Papers HodgeLean.RealDefs HodgeLean.Adapters
open scoped BigOperators Matrix TensorProduct UpperHalfPlane

namespace HodgeLean.Foundations.Program.G34Native.MarkedActualDiagonal

open MarkedFullBasePrymTransport (periods filtration form integralAssembly integralData)
open MarkedPrintedUnitSlit (point select)

local notation "B" => boundary_punctured 17
local notation "o" => FundamentalGroupoid.mk
local notation "hcover" => MarkedFullBaseGlobalSheet.global_projection_isCoveringMap
local notation "hmono" => MarkedCompactTotal.printed_fibre_monodromy_agreement_actual
local notation "walks" => printedCommonWindow_hasWalks hcover hmono
local notation "H" => periods hcover hmono walks
local notation "Fil" => filtration hcover hmono walks
local notation "Q" => form hcover hmono walks
local notation "Prym" => markedPrintedGeometricPrymFamily.toPrymFamily

variable
    (hT1_12 : b2_IsPolarizedTorusFamily (Fin 17 → ℂ) H Fil Q)

set_option hygiene false in
local notation "VHS" => b2b_vhs (Fin 17 → ℂ) H Fil Q hT1_12

set_option hygiene false in
local notation "slitFiltration" =>
  MarkedFullBaseSlitFiltration.integralAssembly_preserves_slit_filtration
    hcover hmono walks hT1_12

variable
    (hT3 : ∀ (b : B) (hb : ∀ j, 0 < (b.val j).re) x y,
      let k := select (point b hb)
      let compare := (integralAssembly hcover hmono walks hT1_12).choose b hb
      (VHS).Q b x y =
        polarizationForm (torusCohomology_cupProductOf ((Prym).fiber k).X)
          ((Prym).nondegenerate k) (compare x) (compare y))

open MarkedActualEigenTransport (actualComplexAction)

local notation "D" => actualD hT1_12 hT3
local notation "ref" => boundary_cover 17 (fun _ ↦ MarkedDiagonalIntegralDataOf.reference D)

set_option maxHeartbeats 400000 in
/-- The diagonal graph comparison uses the actual complex action at the printed reference fibre.
Source: G34 v1.5, §8.2, Lemma 8.3 and §3.2, Lemma 3.5 (checked against source). -/
theorem actualD_reference_operator :
    actualComplexAction hT1_12 slitFiltration hT3 ref = marked_diagonal_operator D :=
  actualD_reference_operator_aux hT1_12 hT3

set_option maxHeartbeats 400000 in
example (x : (D).variation.L.cFiber ref) :
    actualComplexAction hT1_12 slitFiltration hT3 ref x =
      marked_diagonal_operator D x :=
  LinearMap.congr_fun (actualD_reference_operator hT1_12 hT3) x

#print axioms actualD_reference_operator

set_option maxHeartbeats 400000 in
/-- Supply the positive-root holomorphic-family identity premises for the printed Prym
assembly from the common normalized split plane.
Source: G34 v1.5, §8.2, Lemma 8.3 (checked against source). -/
theorem actualD_left_graph_diagonal_patch
    (T : TopologicalSpace.Opens (Fin 17 → ℂ)) (h0 : (0 : Fin 17 → ℂ) ∈ T)
    (Γ : Bool → (Fin 17 → ℂ) → Fin (4 ^ 2) → ℂ)
    (hΓ : ∀ b, AnalyticOnNhd ℂ (Γ b) T)
    (hsplit : ∀ z : ℍ, marked_diagonal_parameter D z ∈ T →
      boundary_untwisted (D).variation (fun _ ↦ (D).reference) (fun _ ↦ z) 1 =
        markedDiagonalPatchGraph D true (Γ true) z ⊔
          markedDiagonalPatchGraph D false (Γ false) z) :
    ∃ Y : ℝ,
      let U : Set ℍ := {z | Y < z.im}
      let S : Set ℍ := U ∩ {z | |z.re| < 1 / 4}
      IsOpen U ∧ IsPreconnected U ∧ IsOpen S ∧ S.Nonempty ∧ S ⊆ U ∧
        (∀ᶠ z in UpperHalfPlane.atImInfty, z ∈ U) ∧
        d1_IsHolomorphicFamilyOn ℂ (markedDiagonalPatchLifted D) U ∧
        d1_IsHolomorphicFamilyOn ℂ (markedDiagonalPatchGraph D true (Γ true)) U ∧
        Set.EqOn (markedDiagonalPatchLifted D) (markedDiagonalPatchGraph D true (Γ true)) S :=
  actualD_left_graph_diagonal_patch_aux hT1_12 hT3 T h0 Γ hΓ hsplit

#print axioms actualD_left_graph_diagonal_patch

end HodgeLean.Foundations.Program.G34Native.MarkedActualDiagonal
