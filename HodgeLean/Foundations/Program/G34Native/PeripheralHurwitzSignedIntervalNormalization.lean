module

public import HodgeLean.Foundations.Program.G34Native.PeripheralHurwitzPositiveNormalization
public import HodgeLean.Foundations.Program.G34Native.PeripheralIntervalWordEquiv

@[expose] public section

/-! # Conjugating either interval sign by a positive Hurwitz letter -/
set_option maxHeartbeats 400000
noncomputable section
namespace HodgeLean.Foundations.Program.G34Native

/-- Positive Hurwitz conjugation retains a finite interval word for either
original interval sign, with every endpoint bound preserved. -/
theorem peripheral_hurwitz_signed_interval_normalization {n : ℕ} (a b : Fin n)
    (hab : b.val = a.val + 1)
    (s : PeripheralIntervalAction (peripheralFreeSphereTuple n))
    (hfinite : s.right < Fin.last n) :
    ∃ v : List (PeripheralIntervalAction (peripheralFreeSphereTuple n)),
      (∀ t ∈ v, t.right < Fin.last n) ∧
      ∀ x, peripheralHurwitzHom a b (s.hom (peripheralHurwitzInvHom a b x)) =
        peripheralActionWord v x := by
  cases hs : s.negative
  · exact peripheral_hurwitz_positive_normalization a b hab s hs hfinite
  · have hne : a ≠ b := by intro h; have := congrArg Fin.val h; omega
    let F : MulAut (FreeGroup (Fin n)) := peripheralHurwitzEquiv a b hne
    obtain ⟨e, he⟩ := s.equiv (peripheral_free_sphere_relation n) (peripheral_free_sphere_universal n)
    obtain ⟨t, _, htr, htn, het⟩ := peripheral_interval_automorphism_inverse
      (peripheralFreeSphereTuple n) (peripheral_free_sphere_relation n)
      (peripheral_free_sphere_universal n) e s he
    have ht : t.negative = false := by rw [htn, hs]; rfl
    obtain ⟨v, hv, hword⟩ := peripheral_hurwitz_positive_normalization a b hab t ht
      (by rw [htr]; exact hfinite)
    let E : MulAut (FreeGroup (Fin n)) := F * e⁻¹ * F⁻¹
    have hE : E.toMonoidHom = peripheralActionWord v := by
      apply MonoidHom.ext
      intro x
      change peripheralHurwitzHom a b ((e⁻¹).toMonoidHom (peripheralHurwitzInvHom a b x)) = _
      rw [het]
      exact hword x
    obtain ⟨u, hu, hEU⟩ := peripheral_interval_word_inverse (peripheralFreeSphereTuple n)
      (peripheral_free_sphere_relation n) (peripheral_free_sphere_universal n)
      (Fin.last n) v hv E hE
    refine ⟨u, hu, ?_⟩
    intro x
    have hEinv : E⁻¹ = F * e * F⁻¹ := by dsimp [E]; group
    have hx := DFunLike.congr_fun hEU x
    rw [hEinv] at hx
    change peripheralHurwitzHom a b (e.toMonoidHom (peripheralHurwitzInvHom a b x)) =
      peripheralActionWord u x at hx
    rw [he] at hx
    exact hx

end HodgeLean.Foundations.Program.G34Native
