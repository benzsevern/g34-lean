module

public import HodgeLean.Foundations.Library.Hilbert.EffectiveCycleWordProductDefs

@[expose] public section

namespace HodgeLean.Foundations.Library.Hilbert

theorem coveredWordProduct_zero_aux
    {ι M : Type*} {F : ι → M → Type*} {V : M → Type*} [∀ m, AddMonoid (V m)]
    (label : ∀ i m, F i m → V m) {P : List ι → Type*}
    (cover : ∀ w, P w → Σ m, WordProductFibre F m w)
    (hsurj : Function.Surjective (cover [])) (m : M) :
    ∃ p : P [], ∃ h : (cover [] p).1 = m,
      (h ▸ wordProductLabel label (cover [] p).1 [] (cover [] p).2) = 0 := by
  obtain ⟨p, hp⟩ := hsurj ⟨m, PUnit.unit⟩
  have label_zero (s : Σ b, WordProductFibre F b []) (h : s.1 = m) :
      (h ▸ wordProductLabel label s.1 [] s.2) = 0 := by
    subst m
    rfl
  have hm : (cover [] p).1 = m := congrArg Sigma.fst hp
  exact ⟨p, hm, label_zero _ hm⟩

theorem coveredWordProduct_append_aux
    {ι M : Type*} {F : ι → M → Type*} {V : M → Type*} [∀ m, AddMonoid (V m)]
    (label : ∀ i m, F i m → V m) {P : List ι → Type*}
    (cover : ∀ w, P w → Σ m, WordProductFibre F m w)
    (u v : List ι) (hsurj : Function.Surjective (cover (u ++ v)))
    {m : M} (p : P u) (q : P v)
    (hp : (cover u p).1 = m) (hq : (cover v q).1 = m) :
    ∃ r : P (u ++ v), ∃ hr : (cover (u ++ v) r).1 = m,
      (hr ▸ wordProductLabel label (cover (u ++ v) r).1 (u ++ v)
        (cover (u ++ v) r).2) =
      (hp ▸ wordProductLabel label (cover u p).1 u (cover u p).2) +
      (hq ▸ wordProductLabel label (cover v q).1 v (cover v q).2) := by
  have append_fibre (a : List ι) (x : WordProductFibre F m a)
      (y : WordProductFibre F m v) :
      ∃ z : WordProductFibre F m (a ++ v),
        wordProductLabel label m (a ++ v) z =
          wordProductLabel label m a x + wordProductLabel label m v y := by
    induction a with
    | nil =>
      exact ⟨y, (zero_add _).symm⟩
    | cons i a ih =>
      obtain ⟨z, hz⟩ := ih x.2
      refine ⟨(x.1, z), ?_⟩
      change label i m x.1 + wordProductLabel label m (a ++ v) z =
        (label i m x.1 + wordProductLabel label m a x.2) + wordProductLabel label m v y
      rw [hz, add_assoc]
  have transport_label (w : List ι) {b : M} (h : b = m) (x : WordProductFibre F b w) :
      wordProductLabel label m w (h ▸ x) = (h ▸ wordProductLabel label b w x) := by
    subst b
    rfl
  obtain ⟨z, hz⟩ := append_fibre u (hp ▸ (cover u p).2) (hq ▸ (cover v q).2)
  rw [transport_label u hp, transport_label v hq] at hz
  obtain ⟨r, hr⟩ := hsurj ⟨m, z⟩
  have lift_label (s : Σ b, WordProductFibre F b (u ++ v)) (h : s = ⟨m, z⟩) :
      Eq.ndrec (motive := V) (wordProductLabel label s.1 (u ++ v) s.2)
        (congrArg Sigma.fst h) =
        wordProductLabel label m (u ++ v) z := by
    subst s
    rfl
  exact ⟨r, congrArg Sigma.fst hr, (lift_label _ hr).trans hz⟩

#print axioms coveredWordProduct_zero_aux
#print axioms coveredWordProduct_append_aux

end HodgeLean.Foundations.Library.Hilbert
