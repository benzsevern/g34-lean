module

public import HodgeLean.Foundations.Program.G34Native.PeripheralHurwitzAction
public import HodgeLean.Foundations.Program.G34Native.PeripheralAdjacentBoundary
public import HodgeLean.Foundations.Program.G34Native.PeripheralFreeSphereTuple
public import HodgeLean.Foundations.Program.G34Native.PeripheralIntervalConstruction

@[expose] public section

/-! # Squared Hurwitz substitutions as signed interval actions -/

set_option maxHeartbeats 400000
noncomputable section
namespace HodgeLean.Foundations.Program.G34Native

/-- A positive squared half-twist is the positive adjacent interval action, with
no sign inversion or permutation of the retained free generators.
Source: Farb–Margalit, A Primer on Mapping Class Groups, §9.3, pure generators. -/
theorem peripheral_hurwitz_square_interval {n : ℕ} (a b : Fin n)
    (hab : b.val = a.val + 1)
    (s : PeripheralIntervalAction (peripheralFreeSphereTuple n))
    (hl : s.left = a.castSucc) (hr : s.right = b.castSucc) (hn : s.negative = false) :
    (peripheralHurwitzHom a b).comp (peripheralHurwitzHom a b) = s.hom := by
  have hne : a ≠ b := by intro h; have := congrArg Fin.val h; omega
  have hB : peripheralIntervalProduct (peripheralFreeSphereTuple n) a.castSucc b.castSucc =
      FreeGroup.of b * FreeGroup.of a := by
    rw [peripheral_adjacent_interval_product _ a.castSucc b.castSucc (show b.castSucc.val = a.castSucc.val + 1 from hab)]
    simp only [peripheralFreeSphereTuple, Fin.lastCases_castSucc]
  apply FreeGroup.ext_hom
  intro k
  have hle : a ≤ b := by change a.val ≤ b.val; omega
  have hmem : (a ≤ k ∧ k ≤ b) ↔ k = a ∨ k = b := by
    constructor
    · intro h
      by_cases hk : k = a
      · exact Or.inl hk
      · right
        apply Fin.ext
        have hne : k.val ≠ a.val := fun he => hk (Fin.ext he)
        have h₁ : a.val ≤ k.val := h.1
        have h₂ : k.val ≤ b.val := h.2
        omega
    · rintro (rfl | rfl)
      · exact ⟨le_rfl, hle⟩
      · exact ⟨hle, le_rfl⟩
  have hs := s.on_generator k.castSucc
  simp only [hl, hr, hn, Bool.false_eq_true, ite_false, hB,
    peripheralFreeSphereTuple, Fin.lastCases_castSucc, Fin.castSucc_le_castSucc_iff] at hs
  change (peripheralHurwitzHom a b) ((peripheralHurwitzHom a b) (FreeGroup.of k)) = _
  rw [peripheral_hurwitz_square_generators a b hne]
  simpa only [hmem] using hs.symm

/-- A negative squared half-twist is the negative adjacent interval action. -/
theorem peripheral_hurwitz_inverse_square_interval {n : ℕ} (a b : Fin n)
    (hab : b.val = a.val + 1)
    (t : PeripheralIntervalAction (peripheralFreeSphereTuple n))
    (hl : t.left = a.castSucc) (hr : t.right = b.castSucc) (hn : t.negative = true) :
    (peripheralHurwitzInvHom a b).comp (peripheralHurwitzInvHom a b) = t.hom := by
  have hne : a ≠ b := by intro h; have := congrArg Fin.val h; omega
  obtain ⟨p, hpl, hpr, hpn⟩ := peripheral_interval_action_exists (peripheralFreeSphereTuple n)
    (peripheral_free_sphere_relation n) (peripheral_free_sphere_universal n)
    a.castSucc b.castSucc (by change a.val ≤ b.val; omega) false
  have hpos := peripheral_hurwitz_square_interval a b hab p hpl hpr hpn
  have hpt : p.hom.comp t.hom = MonoidHom.id _ :=
    peripheral_interval_opposite_comp (peripheralFreeSphereTuple n)
      (peripheral_free_sphere_relation n) (peripheral_free_sphere_universal n)
      p t (hpl.trans hl.symm) (hpr.trans hr.symm) (by rw [hpn, hn]; decide)
  let H := peripheralHurwitzHom a b
  let K := peripheralHurwitzInvHom a b
  have hKH := (peripheral_hurwitz_inverse a b hne).2
  have hK2H2 : (K.comp K).comp (H.comp H) = MonoidHom.id _ := by
    apply MonoidHom.ext
    intro x
    change K (K (H (H x))) = x
    have hi := DFunLike.congr_fun hKH (H x)
    change K (H (H x)) = H x at hi
    rw [hi]
    exact DFunLike.congr_fun hKH x
  calc
    K.comp K = (K.comp K).comp (MonoidHom.id _) := rfl
    _ = (K.comp K).comp (p.hom.comp t.hom) := by rw [hpt]
    _ = ((K.comp K).comp p.hom).comp t.hom := rfl
    _ = (MonoidHom.id _).comp t.hom := by rw [← hpos, hK2H2]
    _ = t.hom := rfl

end HodgeLean.Foundations.Program.G34Native
