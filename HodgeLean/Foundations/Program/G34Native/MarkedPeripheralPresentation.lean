module

public import HodgeLean.Foundations.Program.G34Native.MarkedCoverFamily
public import HodgeLean.Foundations.Program.G34Native.PeripheralPathLift

@[expose] public section

/-! # Peripheral paths on the selected marked covers -/
set_option maxHeartbeats 400000
noncomputable section
open Topology
namespace HodgeLean.Foundations.Program.G34Native

/-- The selected marked cover retains the positive geometric peripheral paths, their
based presentation, and their exact normalized lift endpoints on the same actual map.
Source: Forster, Lectures on Riemann Surfaces, Theorem 8.4; Hatcher §1.3;
Fried, Israel J. Math. 179 (2010), §§1.1–1.2; `exists_of_nielsen_peripheral`. -/
theorem marked_cover_peripheral_presentation {G : Type} [Group G] [Finite G] {r : ℕ}
    {g : Fin r → G} (hr : 2 ≤ r) (hg : b4_Nielsen g) (hne : ∀ j, g j ≠ 1)
    (s : NielsenCoverIndex g) :
    let D := s.markedCover hr hg hne
    ∃ (y : D.puncturedBase) (x : D.puncturedMap ⁻¹' {y})
      (γ : Fin r → FundamentalGroup D.puncturedBase y),
      (List.ofFn γ).reverse.prod = 1 ∧
      (∀ (H : Type) [Group H] (v : Fin r → H), (List.ofFn v).reverse.prod = 1 →
        ∃! φ : FundamentalGroup D.puncturedBase y →* H, ∀ j, φ (γ j) = v j) ∧
      (∀ j, D.puncturedMap_isQuotientCoveringMap.fundamentalGroupToMulOpposite x (γ j) =
        MulOpposite.op (D.root j)) ∧
      ∀ j, ∃ L : PeripheralLasso (Set.range D.branch) y (D.branch j),
        FundamentalGroup.fromPath ⟦L.loop⟧ = γ j ∧
        ∃ Λ : C(unitInterval, D.puncturedSurface),
          (∀ t, D.puncturedMap (Λ t) = L.loop.toContinuousMap.toFun t) ∧
          Λ 0 = x.1 ∧ Λ 1 = D.root j • x.1 := by
  let D := s.markedCover hr hg hne
  have h := s.markedCover_retains hr hg hne
  obtain ⟨y, x, γ, hp, hu, hm, hl, _⟩ := h
  obtain ⟨hprod, huniv⟩ := based_presentation_reverse γ hp hu
  have hmon j : D.puncturedMap_isQuotientCoveringMap.fundamentalGroupToMulOpposite x
      (γ j.rev) = MulOpposite.op (D.root j) := by
    simpa only [Fin.rev_rev] using hm j.rev
  refine ⟨y, x, (fun j ↦ γ j.rev), hprod, huniv, hmon, ?_⟩
  intro j
  have hper : ∃ L : PeripheralLasso (Set.range D.branch) y (D.branch j),
      FundamentalGroup.fromPath ⟦L.loop⟧ = γ j.rev := by
    have hbranch : D.branch j.rev.rev = D.branch j := congrArg D.branch (Fin.rev_rev j)
    exact Eq.mp (congrArg (fun b ↦ ∃ L : PeripheralLasso (Set.range D.branch) y b,
      FundamentalGroup.fromPath ⟦L.loop⟧ = γ j.rev) hbranch) (hl j.rev)
  obtain ⟨L, hL⟩ := hper
  refine ⟨L, hL, ?_⟩
  exact D.lift_peripheral_lasso y x L (D.root j)
    ((congrArg (fun α : FundamentalGroup D.puncturedBase y =>
      D.puncturedMap_isQuotientCoveringMap.fundamentalGroupToMulOpposite x α) hL).trans (hmon j))

#print axioms marked_cover_peripheral_presentation
end HodgeLean.Foundations.Program.G34Native
