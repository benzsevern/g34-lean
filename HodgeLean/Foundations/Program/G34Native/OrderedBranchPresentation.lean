module
-- shake: keep-all

public import HodgeLean.Foundations.Program.G34Native.OrderedBranchPresentationProofs

/-! Implication from an ordered reference presentation and collision-free affine
branch tracks to forward-ordered presentation laws on the moving fibre. -/

@[expose] public section

open Set Topology

namespace HodgeLean.Foundations.Program.G34Native

/-- The chart preserves the forward relation, the universal property and a
positive lasso representative in each original generator slot.
Source: `branch_chart_preserves_affine_track` and the forward-product argument
in `MarkedPlumbingTransportedCoversProofs`. -/
theorem ordered_branch_presentation_map {B : Type*} [TopologicalSpace B] {r : ℕ}
    {D : B → Fin r → OnePoint ℂ} {b₀ t : B}
    (T : BranchConfigurationChart D b₀) (p : Path b₀ t)
    (a : unitInterval → Fin r → ℂ) (ha : Continuous a)
    (hi : ∀ u, Function.Injective (a u))
    (hbranch : ∀ u j, (a u j : OnePoint ℂ) = D (p u) j)
    (R : OrderedBranchPresentation (D b₀)) :
    let δ := R.mappedGamma (t := t) T
    (List.ofFn δ).prod = 1 ∧
      (∀ (H : Type) [Group H] (v : Fin r → H), (List.ofFn v).prod = 1 →
        ∃! φ : FundamentalGroup ↥(Set.range (D t))ᶜ (T.move t R.y) →* H, ∀ j, φ (δ j) = v j) ∧
      ∃ L : ∀ j : Fin r, PeripheralLasso (Set.range (D t)) (T.move t R.y) (D t j.rev),
        ∀ j, FundamentalGroup.fromPath ⟦(L j).loop⟧ = δ j :=
  ordered_branch_presentation_map_aux T p a ha hi hbranch R

example {B : Type*} [TopologicalSpace B] {r : ℕ}
    {D : B → Fin r → OnePoint ℂ} {b₀ t : B}
    (T : BranchConfigurationChart D b₀) (p : Path b₀ t)
    (a : unitInterval → Fin r → ℂ) (ha : Continuous a)
    (hi : ∀ u, Function.Injective (a u))
    (hbranch : ∀ u j, (a u j : OnePoint ℂ) = D (p u) j)
    (R : OrderedBranchPresentation (D b₀)) :
    let δ := R.mappedGamma (t := t) T
    (List.ofFn δ).prod = 1 ∧
      (∀ (H : Type) [Group H] (v : Fin r → H), (List.ofFn v).prod = 1 →
        ∃! φ : FundamentalGroup ↥(Set.range (D t))ᶜ (T.move t R.y) →* H, ∀ j, φ (δ j) = v j) ∧
      ∃ L : ∀ j : Fin r, PeripheralLasso (Set.range (D t)) (T.move t R.y) (D t j.rev),
        ∀ j, FundamentalGroup.fromPath ⟦(L j).loop⟧ = δ j :=
  ordered_branch_presentation_map T p a ha hi hbranch R

/-- Assemble the transported presentation from the same chart and ordered tuple.
Source: `ordered_branch_presentation_map`. -/
noncomputable def OrderedBranchPresentation.move {B : Type*} [TopologicalSpace B] {r : ℕ}
    {D : B → Fin r → OnePoint ℂ} {b₀ t : B}
    (T : BranchConfigurationChart D b₀) (p : Path b₀ t)
    (a : unitInterval → Fin r → ℂ) (ha : Continuous a)
    (hi : ∀ u, Function.Injective (a u))
    (hbranch : ∀ u j, (a u j : OnePoint ℂ) = D (p u) j)
    (R : OrderedBranchPresentation (D b₀)) : OrderedBranchPresentation (D t) :=
  let laws := ordered_branch_presentation_map T p a ha hi hbranch R
  ⟨T.move t R.y, R.mappedGamma T, laws.1, laws.2.1, laws.2.2.choose, laws.2.2.choose_spec⟩

example {B : Type*} [TopologicalSpace B] {r : ℕ}
    {D : B → Fin r → OnePoint ℂ} {b₀ t : B}
    (T : BranchConfigurationChart D b₀) (p : Path b₀ t)
    (a : unitInterval → Fin r → ℂ) (ha : Continuous a)
    (hi : ∀ u, Function.Injective (a u))
    (hbranch : ∀ u j, (a u j : OnePoint ℂ) = D (p u) j)
    (R : OrderedBranchPresentation (D b₀)) (j : Fin r) :
    (R.move T p a ha hi hbranch).gamma j = R.mappedGamma T j :=
  rfl

end HodgeLean.Foundations.Program.G34Native
