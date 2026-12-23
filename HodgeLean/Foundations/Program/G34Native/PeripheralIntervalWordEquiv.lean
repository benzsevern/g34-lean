module

public import HodgeLean.Foundations.Program.G34Native.PeripheralIntervalClosureWords

@[expose] public section

/-! # Actual automorphisms and signed inverses of finite interval words -/
set_option maxHeartbeats 400000
noncomputable section
namespace HodgeLean.Foundations.Program.G34Native

/-- Every interval word retains an actual automorphism with its literal homomorphism. -/
theorem peripheral_interval_word_equiv {A : Type} [Group A] {r : ℕ}
    (δ : Fin r → A) (hp : (List.ofFn δ).reverse.prod = 1)
    (hu : ∀ (H : Type) [Group H] (v : Fin r → H),
      (List.ofFn v).reverse.prod = 1 → ∃! φ : A →* H, ∀ j, φ (δ j) = v j)
    (v : List (PeripheralIntervalAction δ)) :
    ∃ e : MulAut A, e.toMonoidHom = peripheralActionWord v := by
  induction v with
  | nil => exact ⟨1, rfl⟩
  | cons s v ih =>
      obtain ⟨f, hf⟩ := s.equiv hp hu
      obtain ⟨g, hg⟩ := ih
      refine ⟨f * g, ?_⟩
      change f.toMonoidHom.comp g.toMonoidHom = s.hom.comp (peripheralActionWord v)
      rw [hf, hg]

/-- The inverse of an actual interval-word automorphism has a finite signed
interval word with the same retained bound on every right endpoint. -/
theorem peripheral_interval_word_inverse {A : Type} [Group A] {r : ℕ}
    (δ : Fin r → A) (hp : (List.ofFn δ).reverse.prod = 1)
    (hu : ∀ (H : Type) [Group H] (v : Fin r → H),
      (List.ofFn v).reverse.prod = 1 → ∃! φ : A →* H, ∀ j, φ (δ j) = v j)
    (last : Fin r) (v : List (PeripheralIntervalAction δ))
    (hv : ∀ s ∈ v, s.right < last) (e : MulAut A)
    (he : e.toMonoidHom = peripheralActionWord v) :
    ∃ u : List (PeripheralIntervalAction δ), (∀ s ∈ u, s.right < last) ∧
      (e⁻¹).toMonoidHom = peripheralActionWord u := by
  revert e
  induction v with
  | nil =>
      intro e he
      have hid : e = 1 := by
        apply MulEquiv.ext
        intro x
        exact DFunLike.congr_fun he x
      subst e
      exact ⟨[], by simp, rfl⟩
  | cons s v ih =>
      intro e he
      obtain ⟨f, hf⟩ := s.equiv hp hu
      let g := f⁻¹ * e
      have hg : g.toMonoidHom = peripheralActionWord v := by
        apply MonoidHom.ext
        intro x
        apply f.injective
        change f (f.symm (e x)) = f.toMonoidHom (peripheralActionWord v x)
        rw [f.apply_symm_apply, hf]
        exact DFunLike.congr_fun he x
      obtain ⟨u, hu', hgu⟩ := ih (fun t ht => hv t (by simp [ht])) g hg
      obtain ⟨t, _, htr, _, hft⟩ := peripheral_interval_automorphism_inverse δ hp hu f s hf
      refine ⟨u ++ [t], ?_, ?_⟩
      · intro q hq
        rcases List.mem_append.mp hq with hq | hq
        · exact hu' q hq
        · have hq' := List.mem_singleton.mp hq
          subst q
          rw [htr]
          exact hv s (by simp)
      · rw [peripheral_action_word_append]
        have hinv : g⁻¹ * f⁻¹ = e⁻¹ := by dsimp [g]; group
        calc
          (e⁻¹).toMonoidHom = (g⁻¹ * f⁻¹).toMonoidHom := congrArg MulEquiv.toMonoidHom hinv.symm
          _ = (g⁻¹).toMonoidHom.comp (f⁻¹).toMonoidHom := rfl
          _ = _ := by rw [hgu, hft] <;> rfl

end HodgeLean.Foundations.Program.G34Native
