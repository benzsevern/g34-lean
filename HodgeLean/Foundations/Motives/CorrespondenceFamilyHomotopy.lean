module

public import HodgeConjecture.Lemmas.AlgebraicTopology.Singular.RelativeHomotopyInvariance
public import Mathlib.Topology.Homotopy.Affine
public import Mathlib.Analysis.Complex.Basic

@[expose] public section

/-! # Homotopies and supported cohomology classes
-/

noncomputable section
open CategoryTheory AlgebraicTopology.Singular
namespace HodgeLean.Foundations.Motives

/-- Homotopic maps of pairs induce the same pullback on relative cohomology. -/
theorem relativeCohomology_homotopy
    {R : Type} [Field R] {X Y : TopPair} {f g : X ⟶ Y}
    (H : TopPair.Homotopy f g) (n : ℕ) :
    relativeCohomologyMap R n f = relativeCohomologyMap R n g := by
  apply LinearMap.ext
  intro α
  apply (relativeCohomologyEquivDualHomology R X n).injective
  apply LinearMap.ext
  intro z
  simp only [relativeCohomologyEquivDualHomology_relativeCohomologyMap]
  rw [H.congr_relativeHomologyMap n]

/-- Ambient homotopies suffice when the source pair has empty second space. -/
theorem relativeCohomology_homotopy_from_empty
    {R : Type} [Field R] {X : TopCat} {Y : TopPair}
    {f g : TopPair.ofTopCat X ⟶ Y}
    (H : TopCat.Homotopy (TopPair.Hom.fst f) (TopPair.Hom.fst g)) (n : ℕ) :
    relativeCohomologyMap R n f = relativeCohomologyMap R n g := by
  apply relativeCohomology_homotopy (n := n)
  refine { fst := H, snd := ?_, w := ?_ }
  · exact
      { toFun := fun p => PEmpty.elim p.2
        continuous_toFun := by fun_prop
        map_zero_left := fun x => PEmpty.elim x
        map_one_left := fun x => PEmpty.elim x }
  · ext p
    exact PEmpty.elim p.1

/-- A supported class on a product with the complex line has equal ordinary
pullbacks along its constant sections. -/
theorem supported_class_constant_sections
    {R : Type} [Field R] (X : TopCat) (S : Set (X × ℂ)) (a b : ℂ)
    (f g : TopPair.ofTopCat X ⟶ TopPair.ofSubset (X := TopCat.of (X × ℂ)) S)
    (hf : ∀ x, TopPair.Hom.fst f x = (x, a))
    (hg : ∀ x, TopPair.Hom.fst g x = (x, b)) (n : ℕ) :
    relativeCohomologyMap R n f = relativeCohomologyMap R n g := by
  apply relativeCohomology_homotopy_from_empty
  let H := (ContinuousMap.Homotopy.refl (ContinuousMap.id X)).prodMk
    (ContinuousMap.Homotopy.affine (ContinuousMap.const X a) (ContinuousMap.const X b))
  exact H.cast (ContinuousMap.ext fun x => (hf x).symm)
    (ContinuousMap.ext fun x => (hg x).symm)

/-- Classes obtained by restricting one supported class have equal ordinary
pullbacks whenever their maps into the ambient space are homotopic. -/
theorem restricted_classes_pullback_eq
    {R : Type} [Field R] {X : TopCat} {Y₀ Y₁ Z : TopPair}
    (i₀ : Y₀ ⟶ Z) (i₁ : Y₁ ⟶ Z)
    (u₀ : TopPair.ofTopCat X ⟶ Y₀) (u₁ : TopPair.ofTopCat X ⟶ Y₁)
    (H : TopCat.Homotopy (TopPair.Hom.fst (u₀ ≫ i₀))
      (TopPair.Hom.fst (u₁ ≫ i₁)))
    (n : ℕ) (β : RelativeCohomology R Z n)
    (β₀ : RelativeCohomology R Y₀ n) (β₁ : RelativeCohomology R Y₁ n)
    (h₀ : relativeCohomologyMap R n i₀ β = β₀)
    (h₁ : relativeCohomologyMap R n i₁ β = β₁) :
    relativeCohomologyMap R n u₀ β₀ = relativeCohomologyMap R n u₁ β₁ := by
  rw [← h₀, ← h₁]
  have heq := relativeCohomology_homotopy_from_empty (R := R) H n
  have hβ := LinearMap.congr_fun heq β
  simpa only [relativeCohomologyMap_comp, LinearMap.comp_apply] using hβ

end HodgeLean.Foundations.Motives
