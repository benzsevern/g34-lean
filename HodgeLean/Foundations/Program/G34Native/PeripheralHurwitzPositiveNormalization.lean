module

public import HodgeLean.Foundations.Program.G34Native.PeripheralHurwitzIntervalNoncrossing
public import HodgeLean.Foundations.Program.G34Native.PeripheralHurwitzIntervalRightConjugation
public import HodgeLean.Foundations.Program.G34Native.PeripheralHurwitzIntervalLeftConjugation
public import HodgeLean.Foundations.Program.G34Native.PeripheralSingletonInterval

@[expose] public section

/-! # Normalizing a positive interval by any positive adjacent Hurwitz letter -/
set_option maxHeartbeats 400000
noncomputable section
namespace HodgeLean.Foundations.Program.G34Native

/-- Every positive adjacent Hurwitz letter conjugates a positive finite interval
into a finite signed interval word, with all bounds retained.
Source: Farb–Margalit, A Primer on Mapping Class Groups, §9.3. -/
theorem peripheral_hurwitz_positive_normalization {n : ℕ} (a b : Fin n)
    (hab : b.val = a.val + 1)
    (s : PeripheralIntervalAction (peripheralFreeSphereTuple n))
    (hs : s.negative = false) (hfinite : s.right < Fin.last n) :
    ∃ v : List (PeripheralIntervalAction (peripheralFreeSphereTuple n)),
      (∀ t ∈ v, t.right < Fin.last n) ∧
      ∀ x, peripheralHurwitzHom a b (s.hom (peripheralHurwitzInvHom a b x)) =
        peripheralActionWord v x := by
  let r : Fin n := ⟨s.right.val, hfinite⟩
  let l : Fin n := ⟨s.left.val, lt_of_le_of_lt s.ordered hfinite⟩
  have hl : s.left = l.castSucc := Fin.ext rfl
  have hr : s.right = r.castSucc := Fin.ext rfl
  have hlr : l ≤ r := s.ordered
  have hne : a ≠ b := by intro h; have := congrArg Fin.val h; omega
  have hinv := (peripheral_hurwitz_inverse a b hne).1
  by_cases hsingle : l = r
  · have heq : s.left = s.right := hl.trans ((congrArg Fin.castSucc hsingle).trans hr.symm)
    have hsid := peripheral_singleton_interval_hom (peripheralFreeSphereTuple n)
      (peripheral_free_sphere_relation n) (peripheral_free_sphere_universal n) s heq
    refine ⟨[], by simp, ?_⟩
    intro x
    rw [hsid]
    exact DFunLike.congr_fun hinv x
  have hlt : l < r := lt_of_le_of_ne hlr hsingle
  by_cases hcrossR : a = r
  · let d : Fin n := ⟨r.val - 1, by have := r.isLt; omega⟩
    have hld : l ≤ d := by change l.val ≤ r.val - 1; have hlt' : l.val < r.val := hlt; omega
    have hda : a.val = d.val + 1 := by dsimp [d]; rw [hcrossR]; have hlt' : l.val < r.val := hlt; omega
    exact peripheral_hurwitz_interval_right_word l d a b hld hda hab s
      ⟨hl, hr.trans (congrArg Fin.castSucc hcrossR.symm), hs⟩
  by_cases hcrossL : b = l
  · let d : Fin n := ⟨l.val + 1, by have hlt' : l.val < r.val := hlt; have := r.isLt; omega⟩
    have hdr : d ≤ r := by change l.val + 1 ≤ r.val; have hlt' : l.val < r.val := hlt; omega
    have hbd : d.val = b.val + 1 := by dsimp [d]; rw [hcrossL]
    exact peripheral_hurwitz_interval_left_word a b d r hdr hab hbd s
      ⟨hl.trans (congrArg Fin.castSucc hcrossL.symm), hr, hs⟩
  have hpair : ((l ≤ a ∧ a ≤ r) ∧ (l ≤ b ∧ b ≤ r)) ∨
      (¬(l ≤ a ∧ a ≤ r) ∧ ¬(l ≤ b ∧ b ≤ r)) := by
    simp only [Fin.le_def, Fin.ext_iff] at hcrossR hcrossL ⊢
    omega
  have hc := peripheral_hurwitz_noncrossing_commute a b l r hab s hl hr hpair
  refine ⟨[s], ?_, ?_⟩
  · intro t ht
    have ht' := List.mem_singleton.mp ht
    subst t
    exact hfinite
  · intro x
    have h := DFunLike.congr_fun hc (peripheralHurwitzInvHom a b x)
    change peripheralHurwitzHom a b (s.hom (peripheralHurwitzInvHom a b x)) =
      s.hom (peripheralHurwitzHom a b (peripheralHurwitzInvHom a b x)) at h
    rw [show peripheralHurwitzHom a b (peripheralHurwitzInvHom a b x) = x from
      DFunLike.congr_fun hinv x] at h
    exact h

end HodgeLean.Foundations.Program.G34Native
