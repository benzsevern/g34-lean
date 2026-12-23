module

public import HodgeLean.Foundations.AnalyticDivisorAlgebraic24Proofs
public import HodgeLean.Foundations.GeometricIntegralitySchemes

@[expose] public section

/-! # Exterior product normalization helpers
-/


noncomputable section
namespace HodgeLean.Adapters
open CategoryTheory Limits AlgebraicGeometry AlgebraicGeometry.ComplexPoint TopologicalSpace
open HodgeLean.Foundations.AnalyticDivisorAlgebraic24

theorem a3b5_dense_smoothLocus (X : Over (Spec ↧ℂ))
    [IsIntegral X.left] [LocallyOfFiniteType X.hom] :
    Dense (Point.overOpen X.hom.smoothLocus : Set (ComplexPoint X)) := by
  obtain ⟨y, hy⟩ := X.hom.dense_smoothLocus_of_perfectField.nonempty
  letI : Nonempty X.hom.smoothLocus := ⟨⟨y, hy⟩⟩
  exact gaga24_dense_overOpen X X.hom.smoothLocus

set_option backward.isDefEq.respectTransparency false in

theorem a3b5_dense_product_smoothLoci {X Y : Scheme.{0}}
    (f : X ⟶ Spec (CommRingCat.of ℂ)) (g : Y ⟶ Spec (CommRingCat.of ℂ))
    [IsIntegral X] [IsIntegral Y] [LocallyOfFiniteType f] [LocallyOfFiniteType g] :
    Dense (Point.overOpen
      ((pullback.fst f g) ⁻¹ᵁ f.smoothLocus ⊓ (pullback.snd f g) ⁻¹ᵁ g.smoothLocus) :
        Set (ComplexPoint (Over.mk (pullback.fst f g ≫ f)))) := by
  letI : Surjective f := ⟨Function.surjective_to_subsingleton f⟩
  letI : Surjective g := ⟨Function.surjective_to_subsingleton g⟩
  haveI : IsIntegral (pullback f g) :=
    HodgeLean.Foundations.isIntegral_pullback_of_isAlgClosed ℂ X Y f g
  haveI : IsIntegral (Over.mk (pullback.fst f g ≫ f)).left :=
    inferInstanceAs (IsIntegral (pullback f g))
  haveI : LocallyOfFiniteType (Over.mk (pullback.fst f g ≫ f)).hom :=
    inferInstanceAs (LocallyOfFiniteType (pullback.fst f g ≫ f))
  let U := (pullback.fst f g) ⁻¹ᵁ f.smoothLocus
  let V := (pullback.snd f g) ⁻¹ᵁ g.smoothLocus
  have hU : (U : Set (pullback f g : Scheme)).Nonempty := by
    obtain ⟨x, hx⟩ := f.dense_smoothLocus_of_perfectField.nonempty
    obtain ⟨z, hz⟩ := (pullback.fst f g).surjective x
    exact ⟨z, by change pullback.fst f g z ∈ f.smoothLocus; rwa [hz]⟩
  have hV : (V : Set (pullback f g : Scheme)).Nonempty := by
    obtain ⟨y, hy⟩ := g.dense_smoothLocus_of_perfectField.nonempty
    obtain ⟨z, hz⟩ := (pullback.snd f g).surjective y
    exact ⟨z, by change pullback.snd f g z ∈ g.smoothLocus; rwa [hz]⟩
  obtain ⟨z, hz⟩ := nonempty_preirreducible_inter U.isOpen V.isOpen hU hV
  exact @gaga24_dense_overOpen (Over.mk (pullback.fst f g ≫ f)) _ _ (U ⊓ V) ⟨⟨z, hz⟩⟩

#print axioms a3b5_dense_product_smoothLoci
#print axioms a3b5_dense_smoothLocus
end HodgeLean.Adapters
