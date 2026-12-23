module

public import HodgeLean.Foundations.Library.Hilbert.EffectiveCycleWordProductProofs

/-! # Effective cycle witnesses from ordered products

Implication from fibrewise labels and surjective sources of ordered products
to the zero and addition witnesses used by effective cycle coverage. The
statements concern points and their labels. Analytic properness and manifold
sources enter through the geometric realization of these point data.
-/

@[expose] public section

namespace HodgeLean.Foundations.Library.Hilbert

/-- A surjective source for the empty word supplies a zero witness over every base point.
Source: G34 spread route A, group 3. -/
theorem coveredWordProduct_zero
    {ι M : Type*} {F : ι → M → Type*} {V : M → Type*} [∀ m, AddMonoid (V m)]
    (label : ∀ i m, F i m → V m) {P : List ι → Type*}
    (cover : ∀ w, P w → Σ m, WordProductFibre F m w)
    (hsurj : Function.Surjective (cover [])) (m : M) :
    ∃ p : P [], ∃ h : (cover [] p).1 = m,
      (h ▸ wordProductLabel label (cover [] p).1 [] (cover [] p).2) = 0 :=
  coveredWordProduct_zero_aux label cover hsurj m

example
    {ι M : Type*} {F : ι → M → Type*} {V : M → Type*} [∀ m, AddMonoid (V m)]
    (label : ∀ i m, F i m → V m) {P : List ι → Type*}
    (cover : ∀ w, P w → Σ m, WordProductFibre F m w)
    (hsurj : Function.Surjective (cover [])) (m : M) :
    ∃ p : P [], ∃ h : (cover [] p).1 = m,
      (h ▸ wordProductLabel label (cover [] p).1 [] (cover [] p).2) = 0 :=
  coveredWordProduct_zero label cover hsurj m

/-- A surjective source for the appended word lifts the sum of two labels over a common base point.
Source: G34 spread route A, group 3. -/
theorem coveredWordProduct_append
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
      (hq ▸ wordProductLabel label (cover v q).1 v (cover v q).2) :=
  coveredWordProduct_append_aux label cover u v hsurj p q hp hq

example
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
      (hq ▸ wordProductLabel label (cover v q).1 v (cover v q).2) :=
  coveredWordProduct_append label cover u v hsurj p q hp hq

end HodgeLean.Foundations.Library.Hilbert
