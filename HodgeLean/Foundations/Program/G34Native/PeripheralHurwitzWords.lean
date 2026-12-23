module

public import HodgeLean.Foundations.Program.G34Native.PeripheralHurwitzBoundary

@[expose] public section

/-! # Signed Hurwitz letters and their finite words -/

set_option maxHeartbeats 400000
noncomputable section
namespace HodgeLean.Foundations.Program.G34Native

/-- A signed adjacent Hurwitz letter retains both indices and its sign.
Source: Artin, Theory of Braids, Annals of Mathematics 48 (1947), equations (14)–(15). -/
structure PeripheralHurwitzLetter (n : ℕ) where
  left : Fin n
  right : Fin n
  adjacent : right.val = left.val + 1
  negative : Bool

/-- The explicitly invertible substitution specified by a signed letter. -/
def PeripheralHurwitzLetter.equiv {n : ℕ} (s : PeripheralHurwitzLetter n) :
    FreeGroup (Fin n) ≃* FreeGroup (Fin n) :=
  let e := peripheralHurwitzEquiv s.left s.right (by
    intro h
    have hv := congrArg Fin.val h
    have ha := s.adjacent
    omega)
  if s.negative then e.symm else e

/-- Reversing a letter changes only the sign. -/
def PeripheralHurwitzLetter.reverse {n : ℕ} (s : PeripheralHurwitzLetter n) :
    PeripheralHurwitzLetter n := { s with negative := !s.negative }

/-- Sign reversal retains the literal inverse automorphism. -/
theorem PeripheralHurwitzLetter.reverse_equiv {n : ℕ} (s : PeripheralHurwitzLetter n) :
    s.reverse.equiv = s.equiv.symm := by
  unfold PeripheralHurwitzLetter.reverse PeripheralHurwitzLetter.equiv
  cases s.negative <;> rfl

/-- The head substitution acts after the tail substitution. -/
def peripheralHurwitzWord {n : ℕ} : List (PeripheralHurwitzLetter n) →
    FreeGroup (Fin n) →* FreeGroup (Fin n)
  | [] => MonoidHom.id _
  | s :: w => s.equiv.toMonoidHom.comp (peripheralHurwitzWord w)

/-- Both signs retain the whole reversed boundary literally. -/
theorem PeripheralHurwitzLetter.boundary {n : ℕ} (s : PeripheralHurwitzLetter n) :
    s.equiv (List.ofFn (FreeGroup.of : Fin n → _)).reverse.prod =
      (List.ofFn (FreeGroup.of : Fin n → _)).reverse.prod := by
  let hab : s.left ≠ s.right := by
    intro h
    have hv := congrArg Fin.val h
    have ha := s.adjacent
    omega
  let e := peripheralHurwitzEquiv s.left s.right hab
  have he : e (List.ofFn (FreeGroup.of : Fin n → _)).reverse.prod =
      (List.ofFn (FreeGroup.of : Fin n → _)).reverse.prod :=
    peripheral_hurwitz_boundary s.left s.right s.adjacent
  change (if s.negative then e.symm else e) _ = _
  split
  · apply e.injective
    rw [e.apply_symm_apply, he]
  · exact he

/-- Both signs of a Hurwitz letter induce the same swap of peripheral classes. -/
theorem PeripheralHurwitzLetter.conjugacy {n : ℕ} (s : PeripheralHurwitzLetter n)
    (k : Fin n) :
    IsConj (FreeGroup.of (Equiv.swap s.left s.right k)) (s.equiv (FreeGroup.of k)) := by
  let hab : s.left ≠ s.right := by
    intro h
    have hv := congrArg Fin.val h
    have ha := s.adjacent
    omega
  let e := peripheralHurwitzEquiv s.left s.right hab
  have he := peripheral_hurwitz_conjugacy s.left s.right hab
  change IsConj _ ((if s.negative then e.symm else e) _)
  split
  · have h := e.symm.toMonoidHom.map_isConj (he (Equiv.swap s.left s.right k))
    change IsConj
      (e.symm (FreeGroup.of (Equiv.swap s.left s.right (Equiv.swap s.left s.right k))))
      (e.symm (e (FreeGroup.of (Equiv.swap s.left s.right k)))) at h
    rw [Equiv.swap_apply_self, e.symm_apply_apply] at h
    exact h.symm
  · exact he k

/-- Concatenation composes word actions with the head acting after the tail. -/
theorem peripheral_hurwitz_word_append {n : ℕ}
    (u v : List (PeripheralHurwitzLetter n)) :
    peripheralHurwitzWord (u ++ v) = (peripheralHurwitzWord u).comp (peripheralHurwitzWord v) := by
  induction u with
  | nil => rfl
  | cons s u ih =>
      simp only [List.cons_append, peripheralHurwitzWord, ih, MonoidHom.comp_assoc]

end HodgeLean.Foundations.Program.G34Native
