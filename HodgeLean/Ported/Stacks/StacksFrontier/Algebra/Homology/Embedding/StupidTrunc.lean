/-
Licensed under Apache-2.0; see HodgeLean/Ported/Stacks/LICENSE.
Source: https://github.com/AxiomMath/Stacks, commit c496df0d9beea9deaeabcea8492605f9a0a2313b, file StacksFrontier/Algebra/Homology/Embedding/StupidTrunc.lean.
Modified: module path moved under HodgeLean.Ported.Stacks; edits u01-2 to u01-8 of docs/notes/g34-assembly/g34-f1-port-renames.md.
-/
module

public import Mathlib.Algebra.Homology.Embedding.HomEquiv
public import Mathlib.Algebra.Homology.Embedding.StupidTrunc

/-!
# The inclusion and the projection of a stupid truncation

Let `e : c.Embedding c'` be an embedding of complex shapes and `K` a homological complex of
shape `c'`. The stupid truncation `K.stupidTrunc e` agrees with `K` in the degrees in the image
of `e` and vanishes elsewhere.

## Main definitions

* `HomologicalComplex.ιStupidTrunc`: when `e` is `IsTruncGE`, the inclusion
  `K.stupidTrunc e ⟶ K`.
* `HomologicalComplex.πStupidTrunc`: when `e` is `IsTruncLE`, the projection
  `K ⟶ K.stupidTrunc e`.

Both are isomorphisms in the degrees in the image of `e`.
-/

@[expose] public section

open CategoryTheory Category Limits

namespace HomologicalComplex

variable {C : Type*} [Category* C] [HasZeroMorphisms C] [HasZeroObject C]
  {ι ι' : Type*} {c : ComplexShape ι} {c' : ComplexShape ι'}
  (K : HomologicalComplex C c') (e : c.Embedding c')

/-- The differential of a stupid truncation, read through `stupidTruncXIso`. -/
lemma stupidTrunc_d_eq [e.IsRelIff] {i j : ι} {i' j' : ι'} (hi : e.f i = i')
    (hj : e.f j = j') :
    (K.stupidTrunc e).d i' j' = (K.stupidTruncXIso e hi).hom ≫ K.d i' j' ≫
      (K.stupidTruncXIso e hj).inv := by
  subst hi hj
  simp only [stupidTrunc, (K.restriction e).extend_d_eq e rfl rfl, restriction_d, stupidTruncXIso,
    Iso.trans_hom, eqToIso.hom, Iso.trans_inv, eqToIso.inv, assoc]
  erw [eqToHom_refl, eqToHom_refl, id_comp, id_comp]

/-- In a degree `i' = e.f i`, the inclusion of the stupid truncation is `stupidTruncXIso`. -/
lemma ιStupidTrunc_f_stupidTruncXIso [e.IsTruncGE] {i : ι} {i' : ι'} (hi' : e.f i = i') :
    (K.ιStupidTrunc e).f i' = (K.stupidTruncXIso e hi').hom := by
  have h : ∃ k, e.f k = i' := ⟨i, hi'⟩
  obtain rfl : h.choose = i := e.injective_f (by rw [h.choose_spec, hi'])
  simp [ιStupidTrunc_f, ιStupidTruncf, h]

/-- The inclusion of the stupid truncation is natural in the complex. -/
@[reassoc (attr := simp)]
lemma stupidTruncMap_ιStupidTrunc [e.IsTruncGE] {K L : HomologicalComplex C c'} (φ : K ⟶ L) :
    stupidTruncMap φ e ≫ L.ιStupidTrunc e = K.ιStupidTrunc e ≫ φ := by
  ext i' : 1
  by_cases hi' : ∃ i, e.f i = i'
  · obtain ⟨i, hi⟩ := hi'
    simp [K.ιStupidTrunc_f_stupidTruncXIso e hi, L.ιStupidTrunc_f_stupidTruncXIso e hi]
  · exact (K.isZero_stupidTrunc_X e i' (by simpa using hi')).eq_of_src _ _

end HomologicalComplex
