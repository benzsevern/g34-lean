module

public import HodgeLean.Foundations.Library.Families.AbelianDeformPolarisationStabilizerProofs

/-! # Infinitesimal translation stabilizer and unramified rigidity

Unit 8.4 of the closed-fibre polarisation split, over an arbitrary field `k`.

* Implication from the vanishing of the logarithmic translation class of a tangent vector
  to membership of its dual-number point in the translation stabilizer of the line, on the
  split thickening of the closed fibre.
* A tangent vector whose dual-number point factors through a scheme formally unramified
  over `k` is zero.

Not claimed here: the converse of the first statement, representability or finiteness of
the stabilizer, any statement over a base other than a field, and any ampleness input.
The consumer is step 4 of the proof of `ample_translation_tangent_injective_aux`.
-/

public section

noncomputable section

open AlgebraicGeometry CategoryTheory GoodReductionJacobian

namespace HodgeLean.Foundations.Library.Families.AbelianDeformPolarisation

universe u

/-- If the logarithmic translation class of `v` vanishes, the dual-number point of `v`
stabilizes the line on the split thickening.
Source: Edixhoven–van der Geer–Moonen, *Abelian Varieties* (2011 draft), §2, Lemma (2.17)(i)
(checked against source), with the Čech unit calculus of pel-deform Unit 6 and
G34 v1.5 §2.1 (moduli setting, checked against source). -/
theorem isInStabilizer_tangentPoint_of_onH_eq_zero
    {k : Type u} [Field k] (X : Over (Spec (CommRingCat.of k))) (G : RelativeGroupLaw k X.hom)
    (L : X.left.Modules) {K : X.left.OrderedAffineCover} (g : Scheme.Modules.UnitCocycle K.U)
    (hL : Nonempty (Scheme.Modules.glueOfCocycle g ≅ L)) (C : TranslationCocycle X G g)
    (v : Lie X G) (hv : C.onH v = 0) :
    G.IsInStabilizer L (SquareZero.toBase k k)
      ⟨(tangentPoint X G v).val, (tangentPoint X G v).property.1⟩ :=
  isInStabilizer_tangentPoint_of_onH_eq_zero_aux X G L g hL C v hv

/-- A tangent vector whose dual-number point factors through a formally
unramified scheme over `k` is zero.
Source: The Stacks Project (2026), Tag 04F1 (uniqueness of infinitesimal lifts for formally
unramified morphisms; citation not checked against the text, tag as attributed in Mathlib's
`AlgebraicGeometry.FormallyUnramified.hom_ext`). -/
theorem eq_zero_of_tangentPoint_factors_formallyUnramified
    {k : Type u} [Field k] (X : Over (Spec (CommRingCat.of k))) (G : RelativeGroupLaw k X.hom)
    {S : Scheme.{u}} (i : S ⟶ X.left) [FormallyUnramified (i ≫ X.hom)]
    (v : Lie X G) (lift : SquareZero.spec k k ⟶ S)
    (hlift : lift ≫ i = (tangentPoint X G v).val) :
    v = 0 :=
  eq_zero_of_tangentPoint_factors_formallyUnramified_aux X G i v lift hlift

example {k : Type u} [Field k] (X : Over (Spec (CommRingCat.of k))) (G : RelativeGroupLaw k X.hom)
    (L : X.left.Modules) {K : X.left.OrderedAffineCover} (g : Scheme.Modules.UnitCocycle K.U)
    (hL : Nonempty (Scheme.Modules.glueOfCocycle g ≅ L)) (C : TranslationCocycle X G g) :
    G.IsInStabilizer L (SquareZero.toBase k k)
      ⟨(tangentPoint X G 0).val, (tangentPoint X G 0).property.1⟩ :=
  isInStabilizer_tangentPoint_of_onH_eq_zero X G L g hL C 0 (map_zero C.onH)

example {k : Type u} [Field k] (X : Over (Spec (CommRingCat.of k))) (G : RelativeGroupLaw k X.hom)
    (v : Lie X G) (lift : SquareZero.spec k k ⟶ Spec (CommRingCat.of k))
    (hlift : lift ≫ (G.one (𝟙 (Spec (CommRingCat.of k)))).val = (tangentPoint X G v).val) :
    v = 0 := by
  haveI : FormallyUnramified ((G.one (𝟙 (Spec (CommRingCat.of k)))).val ≫ X.hom) := by
    rw [(G.one (𝟙 (Spec (CommRingCat.of k)))).property]
    infer_instance
  exact eq_zero_of_tangentPoint_factors_formallyUnramified X G _ v lift hlift

#print axioms isInStabilizer_tangentPoint_of_onH_eq_zero
#print axioms eq_zero_of_tangentPoint_factors_formallyUnramified

end HodgeLean.Foundations.Library.Families.AbelianDeformPolarisation
