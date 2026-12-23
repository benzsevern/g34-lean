module
-- shake: keep-all

public import HodgeLean.Foundations.Program.G34Native.PeripheralPointPushCocycleProofs

@[expose] public section

noncomputable section

/-! Implication from the based point-push word on a group with marked generators
to crossed-cocycle evaluation on the inverse-transported lasso. The group is
arbitrary; the G34 instance is the fundamental group of the reference fibre. -/

namespace HodgeLean.Foundations.Program.G34Native

/-- Evaluate the inverse-transported lasso for a based point push. The forward
endpoint conjugates every generator in the moving interval by the same word, so it
fixes the boundary product. This identifies the preimage used in character pullback.
Source: Dettweiler–Wewers, Variation of local systems and parabolic cohomology
(2006), §2, Lemma 2.2 and Theorem 2.5; G34 v1.5, §8(ii), Lemmas 8.1 and 8.2. -/
theorem peripheral_interval_cocycle
    {G V : Type*} [Group G] [AddCommGroup V] {r : ℕ}
    (F : G →* G)
    (ρ : G →* Multiplicative (AddAut V)) (u : G → V)
    (hu : ∀ a b, u (a * b) = u a + (ρ a).toAdd (u b))
    (δ : Fin r → G) (left right : Fin r) (turns : ℕ)
    (t : Fin r) (lasso : G) (hmark : lasso = δ t)
    (hword : ∀ s,
      let w := if left ≤ s ∧ s ≤ right then
        (List.prod (((List.finRange _).filter (fun j => left ≤ j ∧ j ≤ right)).reverse.map δ)) ^ turns
        else 1
      F (δ s) = w⁻¹ * δ s * w) :
    let w := if left ≤ t ∧ t ≤ right then
      (List.prod (((List.finRange _).filter (fun j => left ≤ j ∧ j ≤ right)).reverse.map δ)) ^ turns
      else 1
    ∃ lifted : G, F lifted = lasso ∧
      u lifted = u w + (ρ w).toAdd (u (δ t) + (ρ (δ t)).toAdd (u (w⁻¹))) :=
  peripheral_interval_cocycle_aux F ρ u hu δ left right turns t lasso hmark hword

example
    {G V : Type*} [Group G] [AddCommGroup V] {r : ℕ}
    (F : G →* G)
    (ρ : G →* Multiplicative (AddAut V)) (u : G → V)
    (hu : ∀ a b, u (a * b) = u a + (ρ a).toAdd (u b))
    (δ : Fin r → G) (left right : Fin r) (turns : ℕ)
    (t : Fin r) (lasso : G) (hmark : lasso = δ t)
    (hword : ∀ s,
      let w := if left ≤ s ∧ s ≤ right then
        (List.prod (((List.finRange _).filter (fun j => left ≤ j ∧ j ≤ right)).reverse.map δ)) ^ turns
        else 1
      F (δ s) = w⁻¹ * δ s * w) :
    let w := if left ≤ t ∧ t ≤ right then
      (List.prod (((List.finRange _).filter (fun j => left ≤ j ∧ j ≤ right)).reverse.map δ)) ^ turns
      else 1
    ∃ lifted : G, F lifted = lasso ∧
      u lifted = u w + (ρ w).toAdd (u (δ t) + (ρ (δ t)).toAdd (u (w⁻¹))) :=
  peripheral_interval_cocycle F ρ u hu δ left right turns t lasso hmark hword

end HodgeLean.Foundations.Program.G34Native
