module

public import HodgeLean.Foundations.Library.Families.AbelianDeformPolarisationProofs
import HodgeLean.Ported.FLT.Theorems.Thm_GoodReductionJacobian_AbelianSchemePropertyBundle_bijective_specIso_inv_comp_appTop_of_isPullback
import HodgeLean.Ported.FLT.Theorems.Thm_AlgebraicGeometry_GeometricallyIrreducible_geometricallyConnected
import HodgeLean.Ported.FLT.Theorems.Thm_GoodReductionJacobian_RelativeGroupLaw_exists_isClosedImmersion_forall_iff_isInStabilizer

/-! # Closed-fibre polarisation tangent

The logarithmic derivative of the translation difference is injective for
an ample line and is an equivalence on the complex closed fibre. A Rosati
identity on the Mumford bundle relates the tangent actions on a common
refinement. The contingency statements supply the stabilizer and dimension
comparisons for this route.
-/

public section

noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits GoodReductionJacobian
open HodgeLean.Foundations.Library.Families.AbelianDeformCohomology (CechPullback structureCech)
open HodgeLean.Foundations.Library.Families.PolarisedAbelianSchemeOfGrpObj (IsAmpleBySections)

open HodgeLean.Foundations.LefschetzOneOne (holomorphicSheaf)

namespace HodgeLean.Foundations.Library.Families.AbelianDeformPolarisation

universe u

/-- An ample line's logarithmic translation class is injective on the identity tangent.
narrowed to the consumer's field (ℂ via polarisation_tangent_equiv_H1); a general-k need reopens this.
Source: G34 v1.5 §2.1 (moduli setting, checked against source). -/
theorem ample_translation_tangent_injective
    {k : Type} [Field k] [IsAlgClosed k] [CharZero k]
    (X : Over (Spec (CommRingCat.of k))) (G : RelativeGroupLaw k X.hom)
    (hcomm : G.IsCommutative)
    [Smooth X.hom] [IsProper X.hom] [GeometricallyIntegral X.hom]
    (L : X.left.Modules) (hInv : Scheme.Modules.IsInvertible L)
    (hAmp : IsAmpleBySections L X.hom)
    {K : X.left.OrderedAffineCover} (g : Scheme.Modules.UnitCocycle K.U)
    (hL : Nonempty (Scheme.Modules.glueOfCocycle g ≅ L))
    (C : TranslationCocycle X G g) :
    Function.Injective C.onH :=
  ample_translation_tangent_injective_aux X G hcomm L hInv hAmp g hL C

/-- On the complex closed fibre, the logarithmic translation class of the ample
line is a linear equivalence with the same degree-one Čech cohomology.
Source: G34 v1.5 §2.1 (moduli setting, checked against source). -/
theorem polarisation_tangent_equiv_H1
    (X : Over (Spec (CommRingCat.of ℂ))) (G : RelativeGroupLaw ℂ X.hom)
    (hcomm : G.IsCommutative)
    [Smooth X.hom] [IsProper X.hom] [GeometricallyIntegral X.hom]
    (L : X.left.Modules) (hInv : Scheme.Modules.IsInvertible L)
    (hAmp : IsAmpleBySections L X.hom)
    {K : X.left.OrderedAffineCover} (g : Scheme.Modules.UnitCocycle K.U)
    (hL : Nonempty (Scheme.Modules.glueOfCocycle g ≅ L))
    (C : TranslationCocycle X G g) :
    ∃ E : Lie X G ≃ₗ[ℂ] (structureCech X K).homology 1, E.toLinearMap = C.onH :=
  polarisation_tangent_equiv_H1_aux X G hcomm L hInv hAmp g hL C

/-- The Rosati identity on the Mumford bundle intertwines pullback by the given
endomorphism and the tangent of its conjugate. The two cohomology classes
are compared on the specified common refinement.
Source: G34 v1.5 §2.1 (moduli setting, checked against source). -/
theorem polarisation_tangent_intertwines_conjugate
    {k : Type u} [Field k]
    (X : Over (Spec (CommRingCat.of k))) (G : RelativeGroupLaw k X.hom)
    (hcomm : G.IsCommutative)
    (L : X.left.Modules) (hInv : Scheme.Modules.IsInvertible L)
    {K K' : X.left.OrderedAffineCover} (g : Scheme.Modules.UnitCocycle K.U)
    (hL : Nonempty (Scheme.Modules.glueOfCocycle g ≅ L)) (C : TranslationCocycle X G g)
    {I : Type*} (ι : I → (X.left ⟶ X.left)) (hι : ∀ a, ι a ≫ X.hom = X.hom)
    (star : I → I) (hstar : Function.Involutive star)
    (hRosati : Polarisation.RosatiCompatible X.hom G L ι hι star) (a : I)
    (F : CechPullback (Over.homMk (ι a) (hι a) : X ⟶ X) K K')
    (R : CechPullback (𝟙 X) K K')
    (D : Lie X G →ₗ[k] Lie X G)
    (hD : ∀ v, (tangentPoint X G (D v)).val = (tangentPoint X G v).val ≫ ι (star a)) :
    ∀ v, F.onH 1 (C.onH v) = R.onH 1 (C.onH (D v)) :=
  polarisation_tangent_intertwines_conjugate_aux X G hcomm L hInv g hL C ι hι star hstar hRosati a F R D hD

/-- The Rosati identity descends from the common refinement to the original
cover. Its conjugate tangent action is the trace times the identity minus
the tangent action of the generator.
Source: G34 v1.5 §2.1 (moduli setting, checked against source) (Čech refinement). -/
theorem polarisation_tangent_intertwines_conjugate_on_cover
    {k : Type u} [Field k]
    (X : Over (Spec (CommRingCat.of k))) (G : RelativeGroupLaw k X.hom)
    [IsSeparated X.hom]
    (hcomm : G.IsCommutative)
    (L : X.left.Modules) (hInv : Scheme.Modules.IsInvertible L)
    {K K' : X.left.OrderedAffineCover} (g : Scheme.Modules.UnitCocycle K.U)
    (hL : Nonempty (Scheme.Modules.glueOfCocycle g ≅ L)) (C : TranslationCocycle X G g)
    {I : Type*} (ι : I → (X.left ⟶ X.left)) (hι : ∀ a, ι a ≫ X.hom = X.hom)
    (star : I → I) (hstar : Function.Involutive star)
    (hRosati : Polarisation.RosatiCompatible X.hom G L ι hι star) (a : I)
    (F : CechPullback (Over.homMk (ι a) (hι a) : X ⟶ X) K K')
    (R : CechPullback (𝟙 X) K K')
    (U : (structureCech X K).homology 1 →ₗ[k] (structureCech X K).homology 1)
    (hU : ∀ w, R.onH 1 (U w) = F.onH 1 w)
    (trace : k) (D : Lie X G →ₗ[k] Lie X G)
    (hD : ∀ v, (tangentPoint X G (trace • v - D v)).val =
      (tangentPoint X G v).val ≫ ι (star a)) :
    ∀ v, U (C.onH v) = trace • C.onH v - C.onH (D v) :=
  polarisation_tangent_intertwines_conjugate_on_cover_aux
    X G hcomm L hInv g hL C ι hι star hstar hRosati a F R U hU trace D hD

/-- Contingency. The represented closed translation stabilizer of an ample line
is affine.
narrowed to the consumer's field (ℂ via polarisation_tangent_equiv_H1); a general-k need reopens this.
Source: G34 v1.5 §2.1 (moduli setting, checked against source). -/
theorem translation_stabilizer_closedImmersion_projectiveLinear
    {k : Type} [Field k] [IsAlgClosed k]
    (X : Over (Spec (CommRingCat.of k))) (G : RelativeGroupLaw k X.hom)
    (hcomm : G.IsCommutative)
    [Smooth X.hom] [IsProper X.hom] [GeometricallyIntegral X.hom]
    (L : X.left.Modules) (hInv : Scheme.Modules.IsInvertible L)
    (hAmp : IsAmpleBySections L X.hom)
    {S : Scheme.{0}} (i : S ⟶ X.left)
    (hi : IsClosedImmersion i) (hrep : RepresentsStabilizer G L i) :
    IsAffine S :=
  translation_stabilizer_closedImmersion_projectiveLinear_aux X G hcomm L hInv hAmp i hi hrep

/-- Contingency. An affine represented closed translation stabilizer over a
field of characteristic zero is finite étale.
narrowed to the consumer's field (ℂ via polarisation_tangent_equiv_H1); a general-k need reopens this.
Source: G34 v1.5 §2.1 (moduli setting, checked against source). -/
theorem finite_translation_stabilizer_etale
    {k : Type} [Field k] [IsAlgClosed k] [CharZero k]
    (X : Over (Spec (CommRingCat.of k))) (G : RelativeGroupLaw k X.hom)
    (hcomm : G.IsCommutative)
    [Smooth X.hom] [IsProper X.hom] [GeometricallyIntegral X.hom]
    (L : X.left.Modules) (hInv : Scheme.Modules.IsInvertible L)
    {S : Scheme.{0}} (i : S ⟶ X.left)
    (hi : IsClosedImmersion i) (hrep : RepresentsStabilizer G L i) [IsAffine S] :
    IsFinite (i ≫ X.hom) ∧ Etale (i ≫ X.hom) :=
  finite_translation_stabilizer_etale_aux X G hcomm L hInv i hi hrep

/-- Contingency. The complex closed-fibre coherent degree-one space is finite and has dimension at
most that of the tangent space at the identity. Source: G34 v1.5 §2.1, `subsec:moduli` (TeX
l.149-150, moduli setting, checked against source; independent degree-one classes have a nonzero
iterated cup; Čech vanishing above the cover size). -/
theorem complex_abelianVariety_H1_O_finrank
    (X : Over (Spec (CommRingCat.of ℂ))) (G : RelativeGroupLaw ℂ X.hom)
    (hcomm : G.IsCommutative)
    [Smooth X.hom] [IsProper X.hom] [GeometricallyIntegral X.hom]
    (K : X.left.OrderedAffineCover) :
    Module.Finite ℂ ((structureCech X K).homology 1) ∧
      Module.finrank ℂ ((structureCech X K).homology 1) ≤ Module.finrank ℂ (Lie X G) :=
  complex_abelianVariety_H1_O_finrank_aux X G hcomm K

#print axioms ample_translation_tangent_injective
#print axioms polarisation_tangent_equiv_H1
#print axioms polarisation_tangent_intertwines_conjugate
#print axioms polarisation_tangent_intertwines_conjugate_on_cover
#print axioms translation_stabilizer_closedImmersion_projectiveLinear
#print axioms finite_translation_stabilizer_etale
#print axioms complex_abelianVariety_H1_O_finrank

/-- Contingency. The translation stabilizer of the ample line is represented
by a closed subscheme of the abelian variety.
Source: G34 v1.5 §2.1 (moduli setting, checked against source) and
FLT 6e837e75, `RelativeGroupLaw.exists_isClosedImmersion_forall_iff_isInStabilizer`. -/
theorem translation_stabilizer_closed_in_abelianScheme
    {k : Type u} [Field k]
    (X : Over (Spec (CommRingCat.of k))) (G : RelativeGroupLaw k X.hom)
    (hcomm : G.IsCommutative)
    [Smooth X.hom] [IsProper X.hom] [GeometricallyIntegral X.hom]
    (L : X.left.Modules) (hInv : Scheme.Modules.IsInvertible L)
    (hAmp : IsAmpleBySections L X.hom) :
    ∃ (S : Scheme.{u}) (i : S ⟶ X.left), IsClosedImmersion i ∧ RepresentsStabilizer G L i := by
  letI : GeometricallyConnected X.hom := GeometricallyIrreducible.geometricallyConnected X.hom
  have hA : AbelianSchemePropertyBundle k X.hom :=
    ⟨inferInstance, inferInstance, X.hom.isConnected_preimage_singleton, ⟨G⟩⟩
  have hH0 (B : Type u) [CommRing B] [Algebra k B] :
      Function.Bijective (pullback.snd X.hom (Spec.map (CommRingCat.ofHom (algebraMap k B)))).appTop := by
    let σ := Spec.map (CommRingCat.ofHom (algebraMap k B))
    exact (Function.Bijective.of_comp_iff
      (pullback.snd X.hom σ).appTop.hom (Scheme.ΓSpecIso (CommRingCat.of B)).commRingCatIsoToRingEquiv.symm.bijective).mp
      (hA.bijective_specIso_inv_comp_appTop_of_isPullback
        (algebraMap k B) (pullback.snd X.hom σ) (pullback.fst X.hom σ) (IsPullback.of_hasPullback _ _))
  obtain ⟨S, i, hi, hrep⟩ := G.exists_isClosedImmersion_forall_iff_isInStabilizer hH0 L hInv
  exact ⟨S, i, hi, fun _ t x => (hrep t x).symm⟩

end HodgeLean.Foundations.Library.Families.AbelianDeformPolarisation
