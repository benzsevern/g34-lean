module

public import HodgeLean.Foundations.Program.G34Native.PeripheralHurwitzSignedIntervalNormalization

@[expose] public section

/-! # Normalization under the inverse adjacent Hurwitz letter -/
set_option maxHeartbeats 400000
noncomputable section
namespace HodgeLean.Foundations.Program.G34Native

/-- Inverse-letter conjugation is positive-letter conjugation between two signed
adjacent squares, retaining all finite interval bounds. -/
theorem peripheral_hurwitz_inverse_normalization {n : ℕ} (a b : Fin n)
    (hab : b.val = a.val + 1)
    (s : PeripheralIntervalAction (peripheralFreeSphereTuple n))
    (hfinite : s.right < Fin.last n) :
    ∃ v : List (PeripheralIntervalAction (peripheralFreeSphereTuple n)),
      (∀ t ∈ v, t.right < Fin.last n) ∧
      ∀ x, peripheralHurwitzInvHom a b (s.hom (peripheralHurwitzHom a b x)) =
        peripheralActionWord v x := by
  obtain ⟨v, hv, hw⟩ := peripheral_hurwitz_signed_interval_normalization a b hab s hfinite
  have hle : a.castSucc ≤ b.castSucc := by change a.val ≤ b.val; omega
  obtain ⟨p, hpl, hpr, hpn⟩ := peripheral_interval_action_exists (peripheralFreeSphereTuple n)
    (peripheral_free_sphere_relation n) (peripheral_free_sphere_universal n)
    a.castSucc b.castSucc hle true
  obtain ⟨q, hql, hqr, hqn⟩ := peripheral_interval_action_exists (peripheralFreeSphereTuple n)
    (peripheral_free_sphere_relation n) (peripheral_free_sphere_universal n)
    a.castSucc b.castSucc hle false
  have hP := peripheral_hurwitz_inverse_square_interval a b hab p hpl hpr hpn
  have hQ := peripheral_hurwitz_square_interval a b hab q hql hqr hqn
  have hne : a ≠ b := by intro h; have := congrArg Fin.val h; omega
  have hi := (peripheral_hurwitz_inverse a b hne).2
  have hKH (x) : peripheralHurwitzInvHom a b (peripheralHurwitzHom a b x) = x :=
    DFunLike.congr_fun hi x
  refine ⟨p :: (v ++ [q]), ?_, ?_⟩
  · intro t ht
    rcases List.mem_cons.mp ht with rfl | ht
    · rw [hpr]; exact Fin.castSucc_lt_last _
    · rcases List.mem_append.mp ht with ht | ht
      · exact hv t ht
      · have ht' := List.mem_singleton.mp ht
        subst t
        rw [hqr]; exact Fin.castSucc_lt_last _
  · intro x
    change peripheralHurwitzInvHom a b (s.hom (peripheralHurwitzHom a b x)) =
      p.hom (peripheralActionWord (v ++ [q]) x)
    rw [peripheral_action_word_append]
    change peripheralHurwitzInvHom a b (s.hom (peripheralHurwitzHom a b x)) =
      p.hom (peripheralActionWord v (q.hom x))
    rw [← hP, ← hQ, ← hw]
    change peripheralHurwitzInvHom a b (s.hom (peripheralHurwitzHom a b x)) =
      peripheralHurwitzInvHom a b (peripheralHurwitzInvHom a b
        (peripheralHurwitzHom a b (s.hom (peripheralHurwitzInvHom a b
          (peripheralHurwitzHom a b (peripheralHurwitzHom a b x))))))
    simp only [hKH]

end HodgeLean.Foundations.Program.G34Native
