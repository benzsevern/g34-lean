module

public import HodgeLean.Ported.Stacks.Weil.Topology.Sheaves.Cohomology.ProperBaseChangeAbelian

/-!
# Higher direct images of a composite: helper statements (unit C6 of the Leray chain C)

Two one-step inputs of `HodgeLean.Foundations.Library.HigherDirectImage.higherDirectImage_comp_iso_of_acyclic`
(module `HodgeLean.Foundations.Library.HigherDirectImage.Composite`):

* `pushforwardSheafFunctorCompIso`: the direct image of abelian sheaves along `f ≫ g` is the
  direct image along `f` followed by the direct image along `g` (definitionally);
* `rightAcyclic_pushforward_of_injective`: the direct image along `f` of an injective abelian
  sheaf is acyclic for the direct image along `g` (it is injective, the direct image being right
  adjoint to the exact inverse image).

Both are general sheaf theory on topological spaces with no G34 term; they read the ported Stacks
layer (F1: `Stacks.Topology.pushforwardSheafFunctor`, R row 6, and
`Stacks.Cohomology.LerayDegreewise.rightAcyclic_iff_isZero_rightDerived`, the module of R row 7).
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits TopologicalSpace Stacks.Topology

universe u

namespace HodgeLean.Foundations.Library.HigherDirectImage

attribute [local instance] HasDerivedCategory.standard
attribute [local instance 2000] HomotopyCategory.Plus.instHasPointwiseRightDerivedFunctorQuasiIso

variable {X Y Z : TopCat.{u}}

/-- The direct image of abelian sheaves along a composite `f ≫ g` is the direct image along `f`
followed by the direct image along `g`; the identification is the identity. Source: Stacks Project
(online, 2026), Tag 0090 (pushforward along a composite; citation not checked against the text);
Mathlib `TopCat.Presheaf.Pushforward.comp` (the presheaf form, also `Iso.refl`). PAPER: G34 v1.5
(weil-qsqrt3-v1.5.tex) lem:gm, l.472 (Leray for `a = π̄ ∘ p`, step S4). -/
def pushforwardSheafFunctorCompIso (f : X ⟶ Y) (g : Y ⟶ Z) :
    pushforwardSheafFunctor (f ≫ g) ≅
      pushforwardSheafFunctor f ⋙ pushforwardSheafFunctor g :=
  Iso.refl _

/-- The direct image along `f` of an injective abelian sheaf is right acyclic for the direct image
along `g`: it is injective (direct image is right adjoint to the exact inverse image), and injective
objects have no higher right derived functors. Source: Stacks Project (online, 2026), Tag 015M
(hypothesis of the Grothendieck spectral sequence, Lemma 13.22.2; citation not checked against the
text); the same argument as the ported Weil
`TopologicalSpace.ProperBaseChange.rightAcyclic_sections_pushforward_of_injective`. PAPER: G34 v1.5
(weil-qsqrt3-v1.5.tex) lem:gm, l.472 (Leray for `a = π̄ ∘ p`, step S4). -/
theorem rightAcyclic_pushforward_of_injective (f : X ⟶ Y) (g : Y ⟶ Z)
    (I : Sheaf (Opens.grothendieckTopology X) AddCommGrpCat.{u}) (hI : Injective I) :
    (pushforwardSheafFunctor g).rightAcyclic ((pushforwardSheafFunctor f).obj I) := by
  have hI' : Injective ((pushforwardSheafFunctor f).obj I) :=
    Adjunction.map_injective (TopCat.Sheaf.pullbackPushforwardAdjunction AddCommGrpCat.{u} f) I hI
  rw [Stacks.Cohomology.LerayDegreewise.rightAcyclic_iff_isZero_rightDerived]
  intro p hp
  obtain ⟨q, rfl⟩ := Nat.exists_eq_add_of_lt hp
  simpa using Functor.isZero_rightDerived_obj_injective_succ (pushforwardSheafFunctor g) q _

end HodgeLean.Foundations.Library.HigherDirectImage

end
