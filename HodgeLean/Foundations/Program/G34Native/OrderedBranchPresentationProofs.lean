module
-- shake: keep-all

public import HodgeLean.Foundations.Program.G34Native.OrderedBranchPresentationDefs
import HodgeLean.Foundations.Program.G34Native.PeripheralBasedLoopMap

@[expose] public section

open Set Topology

namespace HodgeLean.Foundations.Program.G34Native

theorem ordered_branch_presentation_map_aux {B : Type*} [TopologicalSpace B] {r : ℕ}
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
        ∀ j, FundamentalGroup.fromPath ⟦(L j).loop⟧ = δ j := by
  dsimp only [OrderedBranchPresentation.mappedGamma]
  let f : FundamentalGroup ↥(Set.range (D b₀))ᶜ R.y →*
      FundamentalGroup ↥(Set.range (D t))ᶜ (T.move t R.y) :=
    FundamentalGroup.map ⟨T.move t, (T.move t).continuous⟩ R.y
  change (List.ofFn (fun j ↦ f (R.gamma j))).prod = 1 ∧ _ ∧ _
  refine ⟨?_, ?_, ?_⟩
  · simpa only [map_list_prod, List.map_ofFn, Function.comp_def, map_one]
      using congrArg f R.prod_eq
  · obtain ⟨g, hg⟩ := peripheral_pi1_equiv (T.move t) R.y
    change g.toMonoidHom = f at hg
    change ∀ (H : Type) [Group H] (v : Fin r → H), (List.ofFn v).prod = 1 →
      ∃! φ : FundamentalGroup ↥(Set.range (D t))ᶜ (T.move t R.y) →* H,
        ∀ j, φ (f (R.gamma j)) = v j
    rw [← hg]
    intro H _ v hv
    obtain ⟨φ, hφ, huniq⟩ := R.universal H v hv
    refine ⟨φ.comp g.symm.toMonoidHom, ?_, ?_⟩
    · intro j
      simpa only [MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, g.symm_apply_apply]
        using hφ j
    · intro ψ hψ
      have heq := huniq (ψ.comp g.toMonoidHom) hψ
      apply MonoidHom.ext
      intro x
      simpa only [MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, g.apply_symm_apply]
        using DFunLike.congr_fun heq (g.symm x)
  · have hslot (j : Fin r) :
        ∃ L : PeripheralLasso (Set.range (D t)) (T.move t R.y) (D t j.rev),
          FundamentalGroup.fromPath ⟦L.loop⟧ = f (R.gamma j) := by
      obtain ⟨L, hL⟩ :=
        branch_chart_preserves_affine_track T p a ha hi hbranch R.y j.rev (R.lassos j)
      exact ⟨L, hL.trans (congrArg f (R.lasso_class j))⟩
    choose L hL using hslot
    exact ⟨L, hL⟩

#print axioms ordered_branch_presentation_map_aux

end HodgeLean.Foundations.Program.G34Native
