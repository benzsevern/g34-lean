module

public import HodgeLean.Foundations.Program.G34Native.PeripheralReducedCancellation

@[expose] public section

/-! # A connector reaching a protected middle letter forces Artin shortening -/
set_option maxHeartbeats 400000
noncomputable section
namespace HodgeLean.Foundations.Program.G34Native

/-- An inverse middle letter at the head of the reduced connector forces a
strictly shorter conjugator after multiplying by the signed conjugate.
Source: Artin, Theory of Braids, Annals of Mathematics 48 (1947), pp. 114–115. -/
theorem peripheral_connector_head_shortening {α : Type*} [DecidableEq α]
    (a : α) (sign : Bool) (c d : FreeGroup α)
    (hlast : ∀ b, c.toWord.getLast? ≠ some (a, b))
    (hhead : (c⁻¹ * d).toWord.head? = some (a, !sign)) :
    FreeGroup.norm ((c * FreeGroup.mk [(a, sign)] * c⁻¹) * d) < FreeGroup.norm d := by
  obtain ⟨x, y, z, hc, hd, hw, _⟩ := peripheral_free_product_cancellation c⁻¹ d
  have hx : x = [] := by
    cases hx' : x with
    | nil => rfl
    | cons p xs =>
        have hconn : (c⁻¹ * d).toWord.head? = some p := by rw [hw, hx']; rfl
        have hp : p = (a, !sign) := Option.some.inj (hconn.symm.trans hhead)
        have hinv : (c⁻¹).toWord.head? = some (a, !sign) := by rw [hc, hx', hp]; rfl
        have hmap : c.toWord.getLast?.map (fun p : α × Bool => (p.1, !p.2)) = some (a, !sign) := by
          simpa only [FreeGroup.toWord_inv, FreeGroup.invRev, List.head?_reverse,
            List.getLast?_map] using hinv
        obtain ⟨p, hp, hpa⟩ := Option.map_eq_some_iff.mp hmap
        have hplabel : p.1 = a := congrArg Prod.fst hpa
        have hpeq : p = (a, p.2) := Prod.ext hplabel rfl
        rw [hpeq] at hp
        exact False.elim (hlast p.2 hp)
  simp only [hx, List.nil_append] at hc hw
  rw [← hc, FreeGroup.toWord_inv, FreeGroup.invRev_invRev] at hd
  have hzhead : z.head? = some (a, !sign) := by rw [← hw]; exact hhead
  cases hz : z with
  | nil => simp [hz] at hzhead
  | cons p zs =>
      have hp : p = (a, !sign) := by simpa only [hz, List.head?_cons, Option.some.injEq] using hzhead
      subst p
      have hd' : d = c * FreeGroup.mk [(a, !sign)] * FreeGroup.mk zs := by
        calc
          _ = FreeGroup.mk d.toWord := FreeGroup.mk_toWord.symm
          _ = _ := by
            rw [hd, hz, ← List.singleton_append, ← List.append_assoc,
              ← FreeGroup.mul_mk, ← FreeGroup.mul_mk, FreeGroup.mk_toWord]
      have hflip : FreeGroup.mk [(a, !sign)] = (FreeGroup.mk [(a, sign)])⁻¹ := by
        cases sign <;> rfl
      have heq : (c * FreeGroup.mk [(a, sign)] * c⁻¹) * d = c * FreeGroup.mk zs := by
        rw [hd', hflip]
        group
      have hlen : FreeGroup.norm d = FreeGroup.norm c + zs.length + 1 := by
        unfold FreeGroup.norm
        rw [hd, hz, List.length_append, List.length_cons]
        omega
      have hmul := FreeGroup.norm_mul_le c (FreeGroup.mk zs)
      have hzs := FreeGroup.norm_mk_le (L₁ := zs)
      rw [heq, hlen]
      omega

/-- Absence of local shortening protects the signed middle letter at a connector's head. -/
theorem peripheral_connector_left_reduced {α : Type*} [DecidableEq α]
    (a : α) (sign : Bool) (c d : FreeGroup α)
    (hlast : ∀ b, c.toWord.getLast? ≠ some (a, b))
    (hn : FreeGroup.norm d ≤ FreeGroup.norm ((c * FreeGroup.mk [(a, sign)] * c⁻¹) * d)) :
    FreeGroup.IsReduced ([(a, sign)] ++ (c⁻¹ * d).toWord) := by
  apply List.IsChain.append FreeGroup.IsReduced.singleton FreeGroup.isReduced_toWord
  intro p hp q hq heq
  have hp' : p = (a, sign) := by simpa using hp.symm
  subst p
  by_contra hne
  have hqbool : q.2 = !sign := by
    cases hs : sign <;> cases hq' : q.2 <;> simp_all
  have hqeq : q = (a, !sign) := Prod.ext heq.symm hqbool
  have hhead : (c⁻¹ * d).toWord.head? = some (a, !sign) := by rw [← hqeq]; exact hq
  have hshort := peripheral_connector_head_shortening a sign c d hlast hhead
  omega

/-- If neither adjacent shortening is possible, the reduced connector retains
both of its neighboring positive middle letters. -/
theorem peripheral_connector_middle_reduced {α : Type*} [DecidableEq α]
    (a b : α) (c d : FreeGroup α)
    (hc : ∀ e, c.toWord.getLast? ≠ some (a, e))
    (hd : ∀ e, d.toWord.getLast? ≠ some (b, e))
    (hleft : FreeGroup.norm d ≤ FreeGroup.norm ((c * FreeGroup.of a * c⁻¹) * d))
    (hright : FreeGroup.norm c ≤ FreeGroup.norm ((d * FreeGroup.of b * d⁻¹)⁻¹ * c)) :
    FreeGroup.IsReduced ([(a, true)] ++ (c⁻¹ * d).toWord ++ [(b, true)]) := by
  have hl := peripheral_connector_left_reduced a true c d hc hleft
  have heq : d * FreeGroup.mk [(b, false)] * d⁻¹ = (d * FreeGroup.of b * d⁻¹)⁻¹ := by
    change d * (FreeGroup.of b)⁻¹ * d⁻¹ = _
    group
  have hr := peripheral_connector_left_reduced b false d c hd (by rw [heq]; exact hright)
  have hi := FreeGroup.isReduced_toWord
    (x := (FreeGroup.mk ([(b, false)] ++ (d⁻¹ * c).toWord))⁻¹)
  rw [FreeGroup.toWord_inv, FreeGroup.toWord_mk, hr.reduce_eq,
    FreeGroup.invRev_append] at hi
  have hconn : d⁻¹ * c = (c⁻¹ * d)⁻¹ := by group
  rw [hconn, FreeGroup.toWord_inv, FreeGroup.invRev_invRev] at hi
  change FreeGroup.IsReduced ((c⁻¹ * d).toWord ++ [(b, true)]) at hi
  by_cases hz : (c⁻¹ * d).toWord = []
  · rw [hz]
    simp [FreeGroup.IsReduced]
  · exact FreeGroup.IsReduced.append_overlap hl hi hz

end HodgeLean.Foundations.Program.G34Native
