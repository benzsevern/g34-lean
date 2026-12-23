module

public import HodgeLean.Foundations.Library.Families.AbelianDeformPolarisationRosatiDualProofs

/-! # Rosati identity on dual-number slices

Unit 8.6 of the closed-fibre polarisation split, over an arbitrary field `k`.

* Implication from a Rosati-compatible endomorphism family to an isomorphism, on the split
  thickening `X ×_k Spec k[ε]`, between the pullback along `ι a × 1` of the translation
  difference `t_p^* L ⊗ L^∨` of a dual-number point `p` and the translation difference of
  its image `p ≫ ι (star a)`.
* Implication from an isomorphism of a pulled-back translation difference with another
  translation difference to equality of their logarithmic classes on a common refinement.

Not claimed here: any converse, the descent of the second statement to the original cover (Unit
8.2), any statement over a base other than a field, and any ampleness, smoothness or commutativity
input. The consumer is the proof of `polarisation_tangent_intertwines_conjugate_aux`.
-/

public section

noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits MonoidalCategory GoodReductionJacobian
open HodgeLean.Foundations.Library.Families.AbelianDeformCohomology (CechPullback structureCech)

namespace HodgeLean.Foundations.Library.Families.AbelianDeformPolarisation

universe u

/-- The Rosati comparison of the two Mumford pullbacks, sliced at a dual-number
point, compares the translation differences of `p` and of its conjugate image.
Source: G34 v1.5 §2.1, `def:weiltype` (the Rosati condition `E(ι(a)x, y) = E(x, ι(ā)y)`)
and `subsec:moduli` (checked against source); FLT port at 6e837e75,
`Polarisation.RosatiCompatible`, `Polarisation.mumfordBundle` and `Polarisation.sliceAt`
(checked against source); Mumford, *Abelian Varieties*, 2nd ed. (1974), §20 (the Rosati
involution through `φ_L`), citation not checked against the text. -/
theorem rosati_translate_difference_iso
    {k : Type u} [Field k] (X : Over (Spec (CommRingCat.of k))) (G : RelativeGroupLaw k X.hom)
    (L : X.left.Modules) (hInv : Scheme.Modules.IsInvertible L)
    {I : Type*} (ι : I → (X.left ⟶ X.left)) (hι : ∀ a, ι a ≫ X.hom = X.hom)
    (star : I → I) (hstar : Function.Involutive star)
    (hRosati : Polarisation.RosatiCompatible X.hom G L ι hι star) (a : I)
    (v w : Lie X G) (hw : (tangentPoint X G w).val = (tangentPoint X G v).val ≫ ι (star a)) :
    let t := SquareZero.toBase k k
    let Δ := fun u : Lie X G =>
      (Scheme.Modules.pullback (G.mulRight t
          ⟨(tangentPoint X G u).val, (tangentPoint X G u).property.1⟩)).obj L ⊗
        (Scheme.Modules.pullback (pullback.fst X.hom t)).obj (Scheme.Modules.dual L)
    let φ : pullback X.hom t ⟶ pullback X.hom t :=
      pullback.map X.hom t X.hom t (ι a) (𝟙 _) (𝟙 _) (by simp [hι]) (by simp)
    Nonempty ((Scheme.Modules.pullback φ).obj (Δ v) ≅ Δ w) :=
  rosati_translate_difference_iso_aux X G L hInv ι hι star hstar hRosati a v w hw

/-- Isomorphic translation differences after pullback have equal logarithmic classes on the common
refinement. Source: Hartshorne, *Deformation Theory*, GTM 257 (2010), Ch. 1, Proposition 2.6
(invertible sheaves on `X × Spec k[ε]` restricting to a given one on `X` form an `H¹(X, O_X)`-coset,
through `c ↦ 1 + εc`; checked against source), with the Čech unit calculus and G34 v1.5 §2.1 (moduli
setting, checked against source). -/
theorem translationClass_pullback_eq_of_iso
    {k : Type u} [Field k] (X : Over (Spec (CommRingCat.of k))) (G : RelativeGroupLaw k X.hom)
    (L : X.left.Modules) (hInv : Scheme.Modules.IsInvertible L)
    {K K' : X.left.OrderedAffineCover} (g : Scheme.Modules.UnitCocycle K.U)
    (hL : Nonempty (Scheme.Modules.glueOfCocycle g ≅ L)) (C : TranslationCocycle X G g)
    (f : X ⟶ X) (F : CechPullback f K K') (R : CechPullback (𝟙 X) K K') (v w : Lie X G) :
    let t := SquareZero.toBase k k
    let Δ := fun u : Lie X G =>
      (Scheme.Modules.pullback (G.mulRight t
          ⟨(tangentPoint X G u).val, (tangentPoint X G u).property.1⟩)).obj L ⊗
        (Scheme.Modules.pullback (pullback.fst X.hom t)).obj (Scheme.Modules.dual L)
    let φ : pullback X.hom t ⟶ pullback X.hom t :=
      pullback.map X.hom t X.hom t f.left (𝟙 _) (𝟙 _) (by simp [Over.w f]) (by simp)
    Nonempty ((Scheme.Modules.pullback φ).obj (Δ v) ≅ Δ w) →
      F.onH 1 (C.onH v) = R.onH 1 (C.onH w) :=
  translationClass_pullback_eq_of_iso_aux X G L hInv g hL C f F R v w

example {k : Type u} [Field k] (X : Over (Spec (CommRingCat.of k))) (G : RelativeGroupLaw k X.hom)
    (L : X.left.Modules) (hInv : Scheme.Modules.IsInvertible L)
    {I : Type*} (ι : I → (X.left ⟶ X.left)) (hι : ∀ a, ι a ≫ X.hom = X.hom)
    (star : I → I) (hstar : Function.Involutive star)
    (hRosati : Polarisation.RosatiCompatible X.hom G L ι hι star) (a : I)
    (D : Lie X G →ₗ[k] Lie X G)
    (hD : ∀ v, (tangentPoint X G (D v)).val = (tangentPoint X G v).val ≫ ι (star a))
    (v : Lie X G) :=
  rosati_translate_difference_iso X G L hInv ι hι star hstar hRosati a v (D v) (hD v)

example {k : Type u} [Field k] (X : Over (Spec (CommRingCat.of k))) (G : RelativeGroupLaw k X.hom)
    (L : X.left.Modules) (hInv : Scheme.Modules.IsInvertible L)
    {K K' : X.left.OrderedAffineCover} (g : Scheme.Modules.UnitCocycle K.U)
    (hL : Nonempty (Scheme.Modules.glueOfCocycle g ≅ L)) (C : TranslationCocycle X G g)
    {I : Type*} (ι : I → (X.left ⟶ X.left)) (hι : ∀ a, ι a ≫ X.hom = X.hom)
    (star : I → I) (hstar : Function.Involutive star)
    (hRosati : Polarisation.RosatiCompatible X.hom G L ι hι star) (a : I)
    (F : CechPullback (Over.homMk (ι a) (hι a) : X ⟶ X) K K')
    (R : CechPullback (𝟙 X) K K')
    (D : Lie X G →ₗ[k] Lie X G)
    (hD : ∀ v, (tangentPoint X G (D v)).val = (tangentPoint X G v).val ≫ ι (star a))
    (v : Lie X G) :
    F.onH 1 (C.onH v) = R.onH 1 (C.onH (D v)) :=
  translationClass_pullback_eq_of_iso X G L hInv g hL C (Over.homMk (ι a) (hι a)) F R v (D v)
    (rosati_translate_difference_iso X G L hInv ι hι star hstar hRosati a v (D v) (hD v))

#print axioms rosati_translate_difference_iso
#print axioms translationClass_pullback_eq_of_iso

end HodgeLean.Foundations.Library.Families.AbelianDeformPolarisation
