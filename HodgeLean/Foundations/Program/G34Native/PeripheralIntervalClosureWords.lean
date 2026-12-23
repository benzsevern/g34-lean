module

public import HodgeLean.Foundations.Program.G34Native.PeripheralIntervalConstruction
public import HodgeLean.Foundations.Program.G34Native.PeripheralIntervalWordAppend
public import Mathlib.Algebra.Group.Subgroup.Pointwise

@[expose] public section

/-! # Finite interval words from subgroup closure of actual automorphisms -/
set_option maxHeartbeats 400000
noncomputable section
namespace HodgeLean.Foundations.Program.G34Native

/-- Inverting an actual interval automorphism retains its endpoints and opposite sign. -/
theorem peripheral_interval_automorphism_inverse {A : Type} [Group A] {r : ℕ}
    (δ : Fin r → A) (hp : (List.ofFn δ).reverse.prod = 1)
    (hu : ∀ (H : Type) [Group H] (v : Fin r → H),
      (List.ofFn v).reverse.prod = 1 → ∃! φ : A →* H, ∀ j, φ (δ j) = v j)
    (e : MulAut A) (s : PeripheralIntervalAction δ) (he : e.toMonoidHom = s.hom) :
    ∃ t : PeripheralIntervalAction δ, t.left = s.left ∧ t.right = s.right ∧
      t.negative = !s.negative ∧ (e⁻¹).toMonoidHom = t.hom := by
  obtain ⟨t, htl, htr, htn⟩ := peripheral_interval_action_exists δ hp hu
    s.left s.right s.ordered (!s.negative)
  have hn : s.negative ≠ t.negative := by rw [htn]; cases s.negative <;> decide
  have hst := peripheral_interval_opposite_comp δ hp hu s t htl.symm htr.symm hn
  refine ⟨t, htl, htr, htn, ?_⟩
  apply MonoidHom.ext
  intro x
  apply e.injective
  change e (e.symm x) = e.toMonoidHom (t.hom x)
  rw [e.apply_symm_apply, he]
  exact (DFunLike.congr_fun hst x).symm

/-- Subgroup closure yields a finite interval word when each generating
actual automorphism is a retained interval action. -/
theorem peripheral_interval_closure_words {A : Type} [Group A] {r : ℕ}
    (δ : Fin r → A) (hp : (List.ofFn δ).reverse.prod = 1)
    (hu : ∀ (H : Type) [Group H] (v : Fin r → H),
      (List.ofFn v).reverse.prod = 1 → ∃! φ : A →* H, ∀ j, φ (δ j) = v j)
    (last : Fin r) (S : Set (MulAut A))
    (hS : ∀ e ∈ S, ∃ s : PeripheralIntervalAction δ,
      s.right < last ∧ e.toMonoidHom = s.hom)
    (e : MulAut A) (he : e ∈ Subgroup.closure S) :
    ∃ v : List (PeripheralIntervalAction δ), (∀ s ∈ v, s.right < last) ∧
      ∀ x, e x = peripheralActionWord v x := by
  induction he using Subgroup.closure_induction_left with
  | one => exact ⟨[], by simp, fun _ => rfl⟩
  | mul_left f hf g _ ih =>
      obtain ⟨s, hs, hfs⟩ := hS f hf
      obtain ⟨v, hv, hgv⟩ := ih
      refine ⟨s :: v, ?_, ?_⟩
      · intro t ht
        rcases List.mem_cons.mp ht with rfl | ht
        · exact hs
        · exact hv t ht
      · intro x
        change f.toMonoidHom (g x) = s.hom (peripheralActionWord v x)
        rw [hfs, hgv]
  | inv_mul_cancel f hf g _ ih =>
      obtain ⟨s, hs, hfs⟩ := hS f hf
      obtain ⟨t, _, htr, _, hft⟩ := peripheral_interval_automorphism_inverse δ hp hu f s hfs
      obtain ⟨v, hv, hgv⟩ := ih
      refine ⟨t :: v, ?_, ?_⟩
      · intro u hu
        rcases List.mem_cons.mp hu with rfl | hu
        · rw [htr]; exact hs
        · exact hv u hu
      · intro x
        change (f⁻¹).toMonoidHom (g x) = t.hom (peripheralActionWord v x)
        rw [hft, hgv]

end HodgeLean.Foundations.Program.G34Native
