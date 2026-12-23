module

public import HodgeLean.Foundations.Program.G34Native.MarkedDiagonalLeftPatchProofs

/-! Implication from the marked flat action and the common split diagonal plane
to the left graph identity theorem premises near the cusp. The common split plane
is an input. -/

@[expose] public section

noncomputable section
open Filter Topology HodgeLean.Papers
open scoped BigOperators Matrix UpperHalfPlane
namespace HodgeLean.Foundations.Program.G34Native

local notation "Base" => (Fin 17 → ℂ)

variable {W : TopologicalSpace.Opens Base}
  {s : marked_smoothing_domain W → PrintedCoverIndex}
  (D : MarkedDiagonalIntegralData W s)

local notation "zRef" => (fun _ : Fin 17 ↦ D.reference)
local notation "bRef" => (boundary_cover 17 zRef)
local notation "Ref" => (D.variation.L.cFiber bRef)
local notation "A" => (marked_diagonal_operator D : Module.End ℂ Ref)

/-- Supply `heq` (A3-1), `hP` (A3-2) and `hQ` (A3-3) of
`boundary_holomorphicFamily_eqOn_of_open` in the reference marking of the diagonal
frame used by `marked_diagonal_split_frame` and `marked_smoothing_diagonal_limit_plane`.
Source: G34 v1.5, §8.2 (checked against source); `boundary_splitFrame_patch` and
`boundary_untwisted_inf_eigenspace_of_flat`. -/
theorem marked_left_graph_diagonal_patch
    (J : ∀ b, Module.End ℚ (D.variation.L.fiber b))
    (hJ : ∀ {b c} (γ : Path.Homotopic.Quotient b c) (x : D.variation.L.fiber b),
      D.variation.L.transport γ (J b x) = J c (D.variation.L.transport γ x))
    (hmark : (J bRef).baseChange ℂ = A)
    (T : TopologicalSpace.Opens Base) (h0 : (0 : Base) ∈ T)
    (Γ : Bool → Base → Fin (4 ^ 2) → ℂ)
    (hΓ : ∀ b, AnalyticOnNhd ℂ (Γ b) T)
    (hsplit : ∀ z : ℍ, marked_diagonal_parameter D z ∈ T →
      boundary_untwisted D.variation zRef (fun _ ↦ z) 1 =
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
  marked_left_graph_diagonal_patch_aux D J hJ hmark T h0 Γ hΓ hsplit

example
    (J : ∀ b, Module.End ℚ (D.variation.L.fiber b))
    (hJ : ∀ {b c} (γ : Path.Homotopic.Quotient b c) (x : D.variation.L.fiber b),
      D.variation.L.transport γ (J b x) = J c (D.variation.L.transport γ x))
    (hmark : (J bRef).baseChange ℂ = A)
    (T : TopologicalSpace.Opens Base) (h0 : (0 : Base) ∈ T)
    (Γ : Bool → Base → Fin (4 ^ 2) → ℂ)
    (hΓ : ∀ b, AnalyticOnNhd ℂ (Γ b) T)
    (hsplit : ∀ z : ℍ, marked_diagonal_parameter D z ∈ T →
      boundary_untwisted D.variation zRef (fun _ ↦ z) 1 =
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
  marked_left_graph_diagonal_patch D J hJ hmark T h0 Γ hΓ hsplit

#print axioms marked_left_graph_diagonal_patch

end HodgeLean.Foundations.Program.G34Native
