module
-- shake: keep-all

public import HodgeLean.Foundations.Library.Hilbert.RelativeWordCycleDefs
public import HodgeLean.Foundations.Library.Hilbert.EffectiveCycleWordProduct
public import HodgeLean.Foundations.Library.Hilbert.EffectiveCycleCoverage

@[expose] public section

open AlgebraicGeometry CategoryTheory

namespace HodgeLean.Foundations.Library.Hilbert

universe u

theorem relativeWordCycle_effective_aux
    {M ι : Type*} {X : M → Scheme.{u}} {d : M → ℕ} {A : ι → M → Type*}
    (component : ∀ i m, A i m → RelativeWordCycleComponent (X m) (d m))
    {P : List ι → Type*} (cover : ∀ w, P w → Σ m, WordProductFibre A m w)
    (w : List ι) (p : P w) (x : X (cover w p).1) :
    0 ≤ relativeWordCycle component cover w p x := by
  classical
  let m := (cover w p).1
  have nonnegative : ∀ (v : List ι) (a : WordProductFibre A m v),
      0 ≤ wordProductLabel (fun i n b ↦ (component i n b).cycle) m v a x := by
    intro v
    induction v with
    | nil =>
      intro a
      exact le_rfl
    | cons i v ih =>
      intro a
      change 0 ≤ (component i m a.1).cycle x +
        wordProductLabel (fun j n b ↦ (component j n b).cycle) m v a.2 x
      refine add_nonneg ?_ (ih a.2)
      rw [RelativeWordCycleComponent.cycle, codimensionCycleSubgroup.single_apply]
      split
      · decide
      · exact le_rfl
  exact nonnegative w (cover w p).2

theorem relativeWordCycle_coverage_aux
    {M ι : Type*} {X : M → Scheme.{u}} {d : M → ℕ} {A : ι → M → Type*}
    (component : ∀ i m, A i m → RelativeWordCycleComponent (X m) (d m))
    {P : List ι → Type*} (cover : ∀ w, P w → Σ m, WordProductFibre A m w)
    [∀ m, CompactSpace (X m)]
    (hsurj : ∀ w, Function.Surjective (cover w))
    (hcomponent : ∀ m (x : X m), Order.coheight x = d m →
      ∃ i, ∃ a : A i m, (component i m a).point.val = x)
    (m : M) (c : codimensionCycleSubgroup (X m) (d m)) (hc : ∀ x, 0 ≤ c x) :
    ∃ w, ∃ p : P w, ∃ h : (cover w p).1 = m, (h ▸ relativeWordCycle component cover w p) = c := by
  let label := fun i n a ↦ (component i n a).cycle
  refine effectiveCycleCoverage_of_zero_single_add X d
    (fun w p ↦ (cover w p).1) (relativeWordCycle component cover)
    (hzero := ?_) (hsingle := ?_) (hadd := ?_) m c hc
  · intro basePoint
    obtain ⟨p, h, hz⟩ := coveredWordProduct_zero label cover (hsurj []) basePoint
    exact ⟨[], p, h, hz⟩
  · intro basePoint x hx
    obtain ⟨i, a, ha⟩ := hcomponent basePoint x hx
    let tuple : Σ n, WordProductFibre A n [i] := ⟨basePoint, (a, PUnit.unit)⟩
    obtain ⟨p, hp⟩ := hsurj [i] tuple
    have liftLabel (s : Σ n, WordProductFibre A n [i]) (h : s = tuple) :
        Eq.ndrec (motive := fun n ↦ codimensionCycleSubgroup (X n) (d n))
          (wordProductLabel label s.1 [i] s.2) (congrArg Sigma.fst h) =
          (component i basePoint a).cycle := by
      subst s
      change (component i basePoint a).cycle + 0 = _
      exact add_zero _
    have hpoint : (component i basePoint a).point = ⟨x, hx⟩ := Subtype.ext ha
    have hsingle : (component i basePoint a).cycle =
        codimensionCycleSubgroup.single x hx 1 :=
      congrArg (fun y : {z : X basePoint // Order.coheight z = d basePoint} ↦
        codimensionCycleSubgroup.single y.val y.property 1) hpoint
    exact ⟨[i], p, congrArg Sigma.fst hp, (liftLabel _ hp).trans hsingle⟩
  · rintro basePoint a b ⟨u, p, hp, ha⟩ ⟨v, q, hq, hb⟩
    obtain ⟨r, hr, hab⟩ :=
      coveredWordProduct_append label cover u v (hsurj (u ++ v)) p q hp hq
    change (hr ▸ relativeWordCycle component cover (u ++ v) r) =
      (hp ▸ relativeWordCycle component cover u p) +
      (hq ▸ relativeWordCycle component cover v q) at hab
    rw [ha, hb] at hab
    exact ⟨u ++ v, r, hr, hab⟩

end HodgeLean.Foundations.Library.Hilbert
