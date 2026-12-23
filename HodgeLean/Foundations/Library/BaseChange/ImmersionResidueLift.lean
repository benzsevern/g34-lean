module

public import Mathlib.AlgebraicGeometry.ResidueField
public import Mathlib.AlgebraicGeometry.Morphisms.Immersion

/-! # Residue points lift through immersions

For a preimmersion `f : X ⟶ Y` (an embedding with surjective stalk maps, for example an
immersion) and a point `x` of `X`, the residue field map `κ(f x) ⟶ κ(x)` is an isomorphism, so
the residue point `Spec κ(f x) ⟶ Y` factors through `f`.

* `isIso_residueFieldMap_of_surjectiveOnStalks`: the residue field map is an isomorphism.
* `fromSpecResidueField_lift_of_surjectiveOnStalks`: the factorization of the residue point.
-/

@[expose] public section

noncomputable section

open CategoryTheory AlgebraicGeometry

namespace HodgeLean.Foundations.Library.BaseChange.ImmersionResidueLift

/-- A morphism with surjective stalk maps induces isomorphisms of residue fields: the residue
field map is surjective (it is the stalk map followed by the residue map) and a homomorphism of
fields is injective.
Source: Stacks Project (2026), Lemma 26.23.1 (Tag 01KD) for the stalk maps of an immersion,
and Section 26.11 (Tag 01HV) for residue fields, citation not checked against the text. -/
theorem isIso_residueFieldMap_of_surjectiveOnStalks {X Y : Scheme.{0}} (f : X ⟶ Y)
    [SurjectiveOnStalks f] (x : X) : IsIso (f.residueFieldMap x) := by
  have hsurj : Function.Surjective (f.residueFieldMap x) := by
    intro z
    obtain ⟨s, rfl⟩ := X.residue_surjective x z
    obtain ⟨r, rfl⟩ := f.stalkMap_surjective x s
    refine ⟨Y.residue (f x) r, ?_⟩
    rw [← CommRingCat.comp_apply, ← CommRingCat.comp_apply,
      Scheme.residue_residueFieldMap]
  have hinj : Function.Injective (f.residueFieldMap x) :=
    (f.residueFieldMap x).hom.injective
  exact (ConcreteCategory.isIso_iff_bijective _).mpr ⟨hinj, hsurj⟩

/-- The residue point of `Y` at the image of `x` factors through a morphism with surjective
stalk maps.
Source: Stacks Project (2026), Lemma 26.23.1 (Tag 01KD) and Section 26.13 (Tag 01J5), points
of schemes as morphisms from spectra of fields, citation not checked against the text. -/
theorem fromSpecResidueField_lift_of_surjectiveOnStalks {X Y : Scheme.{0}} (f : X ⟶ Y)
    [SurjectiveOnStalks f] (x : X) :
    ∃ u : Spec (Y.residueField (f x)) ⟶ X, u ≫ f = Y.fromSpecResidueField (f x) := by
  haveI := isIso_residueFieldMap_of_surjectiveOnStalks f x
  refine ⟨inv (Spec.map (f.residueFieldMap x)) ≫ X.fromSpecResidueField x, ?_⟩
  rw [Category.assoc, ← Scheme.Hom.SpecMap_residueFieldMap_fromSpecResidueField,
    IsIso.inv_hom_id_assoc]

#print axioms isIso_residueFieldMap_of_surjectiveOnStalks
#print axioms fromSpecResidueField_lift_of_surjectiveOnStalks

end HodgeLean.Foundations.Library.BaseChange.ImmersionResidueLift
