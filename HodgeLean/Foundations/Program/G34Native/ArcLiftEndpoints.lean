module

public import HodgeLean.Foundations.Program.G34Native.ArcSheetPrefixes

@[expose] public section

/-! # Exact endpoints for the ordered lifted arcs -/
set_option maxHeartbeats 400000
noncomputable section
open Topology
namespace HodgeLean.Foundations.Program.G34Native

/-- At any puncture count, the lift of the ith arc on sheet x ends at
`x Qᵢ⁻¹` times the endpoint of the zeroth arc. The geometric input is an equality
of actual based path classes, rather than branchwise conjugacy of deck elements.
Source: Hatcher, Algebraic Topology, §1.3; `hg3_arc_endpoint_aux`, without its
fixed sphere configuration and thirteen-puncture restriction. -/
theorem arc_lift_endpoint {X U G : Type*} [TopologicalSpace X]
    [TopologicalSpace U] [Group G] [MulAction G U] {π : U → X}
    (hπ : IsQuotientCoveringMap π G) {a b : X} (u : π ⁻¹' {a})
    {r : ℕ} (hr : 0 < r) (g : Fin r → G)
    (γ : Fin r → FundamentalGroup X a) (F : Fin r → Path a b)
    (hclass : ∀ i, FundamentalGroup.fromPath
      ⟦(F i).trans (F (finRotate r i)).symm⟧ = γ i)
    (hroot : ∀ i, hπ.fundamentalGroupToMulOpposite u (γ i) = MulOpposite.op (g i))
    (Δ : C(unitInterval, U)) (hΔ : ∀ t, π (Δ t) = F ⟨0, hr⟩ t)
    (hΔ0 : Δ 0 = (u : U)) (i : Fin r) (x : G) (Γ : C(unitInterval, U))
    (hΓ : ∀ t, π (Γ t) = F i t) (hΓ0 : Γ 0 = x • (u : U)) :
    Γ 1 = (x * (hg2_Q g i)⁻¹) • Δ 1 := by
  let T (j : Fin r) : π ⁻¹' {b} := hπ.isCoveringMap.monodromy ⟦F j⟧ u
  have hs (j : Fin r) : (T j : U) = g j • (T (finRotate r j) : U) := by
    apply arc_monodromy_step hπ u
    rw [hclass, hroot]
  have hp := arc_sheet_prefixes hr g (fun j => (T j : U)) hs i
  have hΔ1 : (T ⟨0, hr⟩ : U) = Δ 1 :=
    hπ.isCoveringMap.monodromy_eq_apply_one (funext hΔ) hΔ0
  have he := hπ.isCoveringMap.monodromy_eq_apply_one
    (e := hπ.toPermFiber a x u) (γ := F i) (Γ := Γ) (funext hΓ) hΓ0
  rw [← he, hπ.monodromy_toPermFiber]
  change x • (T i : U) = _
  rw [hp, hΔ1, mul_smul]

#print axioms arc_lift_endpoint
end HodgeLean.Foundations.Program.G34Native
