module

public import HodgeLean.Foundations.Motives.CorrespondenceSingularProductTraceRelativeLift
public import HodgeLean.Foundations.Motives.CorrespondenceSupportNaturality

@[expose] public section

/-! # Original product supports retained under target support enlargement
-/
noncomputable section
open CategoryTheory AlgebraicTopology.Singular TopologicalSpace
open HodgeLean.Foundations.Singular
namespace HodgeLean.Foundations.Motives

/-- A support contained in the inverse image of the specified target support
provides the actual identity map of ambient product pairs.
Source: Hatcher, Algebraic Topology, §2.1, maps of pairs. -/
def productSupportEnlargement (X Y : TopCat.{0}) (T : Set (X × Y)) (S : Set Y)
    (h : ∀ x ∈ T, x.2 ∈ S) :
    firstFactorProductPair X (TopPair.ofSubset (X := Y) Sᶜ) ⟶
      TopPair.ofSubset (X := TopCat.of (X × Y)) Tᶜ :=
  TopPair.ofHom (𝟙 (TopCat.of (X × Y)))
    (TopCat.ofHom ⟨fun x => ⟨(x.1, x.2.val), fun hx => x.2.property (h _ hx)⟩,
      (continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd)).subtype_mk _⟩)
    rfl

example (X Y : TopCat.{0}) (T : Set (X × Y)) (S : Set Y)
    (h : ∀ x ∈ T, x.2 ∈ S) (x : X × Y) :
    (productSupportEnlargement X Y T S h).hom.right x = x := rfl

end HodgeLean.Foundations.Motives
