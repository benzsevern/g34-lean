module

public import HodgeLean.Foundations.Program.G34Native.PeripheralMinimalConjugators

@[expose] public section

/-! # Maximal boundary cancellation between two reduced free words -/
set_option maxHeartbeats 400000
noncomputable section
namespace HodgeLean.Foundations.Program.G34Native

/-- Two reduced words split into retained outer pieces and a common inverse
boundary piece; the concatenated outer pieces are reduced.
Source: Artin, Theory of Braids, Annals of Mathematics 48 (1947), pp. 114–115. -/
theorem peripheral_reduced_cancellation_split {α : Type*} [DecidableEq α]
    (u v : List (α × Bool)) (hu : FreeGroup.IsReduced u) (hv : FreeGroup.IsReduced v) :
    ∃ x y z : List (α × Bool), u = x ++ y ∧ v = FreeGroup.invRev y ++ z ∧
      FreeGroup.IsReduced (x ++ z) := by
  classical
  revert v
  induction u using List.reverseRecOn with
  | nil =>
      intro v hv
      exact ⟨[], [], v, rfl, rfl, hv⟩
  | append_singleton u p ih =>
      intro v hv
      cases v with
      | nil => exact ⟨u ++ [p], [], [], by simp, rfl, by simpa using hu⟩
      | cons q v =>
          by_cases hb : p.1 = q.1 → p.2 = q.2
          · refine ⟨u ++ [p], [], q :: v, by simp, rfl, ?_⟩
            apply List.IsChain.append hu hv
            intro r hr s hs
            have hr' : r = p := by simpa using hr.symm
            have hs' : s = q := by simpa using hs.symm
            subst r
            subst s
            exact hb
          · have hlabel : p.1 = q.1 := by
              by_contra h
              exact hb (fun h' => False.elim (h h'))
            have hne : p.2 ≠ q.2 := fun h => hb (fun _ => h)
            have hbool : q.2 = !p.2 := by
              cases hp : p.2 <;> cases hq : q.2 <;> simp_all
            have hq : q = (p.1, !p.2) := Prod.ext hlabel.symm hbool
            have hu' : FreeGroup.IsReduced u := hu.left_of_append
            have hv' : FreeGroup.IsReduced v := hv.tail
            obtain ⟨x, y, z, hx, hz, hred⟩ := ih hu' v hv'
            refine ⟨x, y ++ [p], z, ?_, ?_, hred⟩
            · rw [hx, List.append_assoc]
            · have hinv : FreeGroup.invRev (y ++ [p]) = (p.1, !p.2) :: FreeGroup.invRev y := by
                rw [FreeGroup.invRev_append]
                rfl
              rw [hinv, hq, hz]
              rfl

/-- Maximal boundary cancellation retains the exact product word and its exact
loss of length, twice the cancelled boundary length. -/
theorem peripheral_free_product_cancellation {α : Type*} [DecidableEq α]
    (a b : FreeGroup α) :
    ∃ x y z : List (α × Bool),
      a.toWord = x ++ y ∧ b.toWord = FreeGroup.invRev y ++ z ∧
      (a * b).toWord = x ++ z ∧
      FreeGroup.norm (a * b) + 2 * y.length = FreeGroup.norm a + FreeGroup.norm b := by
  obtain ⟨x, y, z, ha, hb, hred⟩ := peripheral_reduced_cancellation_split
    a.toWord b.toWord FreeGroup.isReduced_toWord FreeGroup.isReduced_toWord
  have ha' : a = FreeGroup.mk x * FreeGroup.mk y := by
    calc
      _ = FreeGroup.mk a.toWord := FreeGroup.mk_toWord.symm
      _ = _ := by rw [ha, ← FreeGroup.mul_mk]
  have hb' : b = (FreeGroup.mk y)⁻¹ * FreeGroup.mk z := by
    calc
      _ = FreeGroup.mk b.toWord := FreeGroup.mk_toWord.symm
      _ = _ := by rw [hb, ← FreeGroup.mul_mk, ← FreeGroup.inv_mk]
  have hprod : a * b = FreeGroup.mk (x ++ z) := by
    calc
      _ = FreeGroup.mk x * FreeGroup.mk z := by rw [ha', hb']; group
      _ = _ := FreeGroup.mul_mk
  have hword : (a * b).toWord = x ++ z := by
    rw [hprod, FreeGroup.toWord_mk, hred.reduce_eq]
  refine ⟨x, y, z, ha, hb, hword, ?_⟩
  unfold FreeGroup.norm
  rw [hword, ha, hb, List.length_append, List.length_append, List.length_append,
    FreeGroup.invRev_length]
  omega

end HodgeLean.Foundations.Program.G34Native
