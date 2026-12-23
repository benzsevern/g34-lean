module

public import HodgeLean.Foundations.Library.Representation.InvolutionPartition
public import Mathlib.Data.Fintype.BigOperators

@[expose] public section

/-! # Products in the retained orientation of an involution -/
noncomputable section
namespace HodgeLean.Foundations
attribute [local instance] Classical.decEq Classical.propDecidable
variable {A : Type} [Fintype A] (c : A → A) (hc : Function.Involutive c) (s : A)

/-- The two orientations and the fixed points form one finite partition.
Source: the orbit partition of an involution. -/
def involutionProductIndex :
    ((InvolutionPairIndex c s ⊕ InvolutionPairIndex c s) ⊕ {a : A // c a = a}) → A :=
  Sum.elim (Sum.elim Subtype.val (fun i => c i.val)) Subtype.val

include hc

/-- No factor occurs twice in the oriented partition.
Source: asymmetry of the selected pair orientation. -/
theorem involutionProductIndex_injective : Function.Injective (involutionProductIndex c s) := by
  intro a b h
  rcases a with (i | i) | i <;> rcases b with (j | j) | j
  · exact congrArg (Sum.inl ∘ Sum.inl) (Subtype.ext h)
  · exact False.elim (involutionPairIndex_not_opposite c hc s i j h)
  · exact False.elim (i.property.1 (by change i.val = j.val at h; rw [h, j.property]))
  · exact False.elim (involutionPairIndex_not_opposite c hc s j i h.symm)
  · exact congrArg (Sum.inl ∘ Sum.inr) (Subtype.ext (hc.injective h))
  · apply False.elim
    apply i.property.1
    change c i.val = j.val at h
    have hh : i.val = j.val := (hc i.val).symm.trans ((congrArg c h).trans j.property)
    exact h.trans hh.symm
  · exact False.elim (j.property.1 (by change i.val = j.val at h; rw [← h, i.property]))
  · apply False.elim
    apply j.property.1
    change i.val = c j.val at h
    have hh : j.val = i.val := (hc j.val).symm.trans ((congrArg c h.symm).trans i.property)
    exact h.symm.trans hh.symm
  · exact congrArg Sum.inr (Subtype.ext h)

/-- The partition retains every factor, including fixed points.
Source: the orbit partition of an involution. -/
theorem involutionProductIndex_surjective : Function.Surjective (involutionProductIndex c s) := by
  intro a
  rcases involutionPairIndex_covers c hc s a with ha | ⟨i, hi⟩ | ⟨i, hi⟩
  · exact ⟨Sum.inr ⟨a, ha⟩, rfl⟩
  · exact ⟨Sum.inl (Sum.inl i), hi.symm⟩
  · exact ⟨Sum.inl (Sum.inr i), hi.symm⟩

/-- Regroup any commutative product in precisely the specified pair orientation.
Source: finite product reindexing along the involution orbit partition. -/
theorem involution_oriented_product {M : Type*} [CommMonoid M]
    [Fintype (InvolutionPairIndex c s)] [Fintype {a : A // c a = a}] (f : A → M) :
    (∏ a, f a) =
      ((∏ i : InvolutionPairIndex c s, f i.val) *
        ∏ i : InvolutionPairIndex c s, f (c i.val)) *
        ∏ i : {a : A // c a = a}, f i.val := by
  classical
  let e := Equiv.ofBijective (involutionProductIndex c s)
    ⟨involutionProductIndex_injective c hc s, involutionProductIndex_surjective c hc s⟩
  calc
    _ = ∏ a, f (e a) := (Fintype.prod_equiv e (fun a => f (e a)) f (fun _ => rfl)).symm
    _ = _ := by simp only [e, Equiv.ofBijective_apply, involutionProductIndex,
      Fintype.prod_sum_type, Sum.elim_inl, Sum.elim_inr]

end HodgeLean.Foundations
