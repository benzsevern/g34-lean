module

public import HodgeLean.Adapters.NormalConeB2Punctured
public import HodgeLean.Adapters.NormalConeB2Spec

@[expose] public section

/-! # Geometric deformation to the normal cone: proof obligations -/

noncomputable section
namespace HodgeLean.Adapters
open CategoryTheory Limits AlgebraicGeometry

universe u

theorem a3b2_localization_aux
    (R : Type*) [CommRing R] (I : Ideal R) (f : R) :
    letI : Algebra (a3cc3_deformationAlgebra I)
        (a3cc3_deformationAlgebra (I.map (algebraMap R (Localization.Away f)))) :=
      (a3b2_deformationMap (algebraMap R (Localization.Away f)) I _ le_rfl).toAlgebra
    IsLocalization.Away (algebraMap R (a3cc3_deformationAlgebra I) f)
      (a3cc3_deformationAlgebra (I.map (algebraMap R (Localization.Away f)))) :=
  a3b2_isLocalization_away I f

theorem a3b2_exists_aux
    (k : Type u) [Field k] (X : Scheme.{u})
    (p : X ⟶ Spec (CommRingCat.of k)) (I : X.IdealSheafData) :
    Nonempty (A3b2Deformation k X p I) :=
  ⟨a3b2_family k X p I⟩

theorem a3b2_punctured_isIso_aux
    {k : Type u} [Field k] {X : Scheme.{u}}
    {p : X ⟶ Spec (CommRingCat.of k)} {I : X.IdealSheafData} (D : A3b2Deformation k X p I) :
    IsIso (a3b2_puncturedComparison D) :=
  a3b2_punctured_isIso' D

theorem a3b2_unitFibre_aux
    {k : Type u} [Field k] {X : Scheme.{u}}
    {p : X ⟶ Spec (CommRingCat.of k)} {I : X.IdealSheafData} (D : A3b2Deformation k X p I) :
    IsIso (a3b2_unitFibreMap D) :=
  a3b2_unitFibre' D

theorem a3b2_zeroFibre_cone_aux
    {k : Type u} [Field k] {X : Scheme.{u}}
    {p : X ⟶ Spec (CommRingCat.of k)} {I : X.IdealSheafData} (D : A3b2Deformation k X p I)
    (U : X.affineOpens) :
    ∃ e : ((pullback.fst D.toLine (a3b2_point k 0)) ⁻¹ᵁ (D.toX ⁻¹ᵁ U.1)).toScheme ≅
        Spec (CommRingCat.of (a3cc3_normalConeRing (I.ideal U))),
      e.hom ≫ Spec.map (CommRingCat.ofHom (a3b2_coneQuotient (I.ideal U))) =
        a3b2_zeroFibreRestrict D U ≫ (D.chart U).hom :=
  a3b2_zeroFibre_cone' D U

theorem a3b2_flat_aux
    {k : Type u} [Field k] {X : Scheme.{u}}
    {p : X ⟶ Spec (CommRingCat.of k)} {I : X.IdealSheafData} (D : A3b2Deformation k X p I) :
    Flat D.toLine :=
  a3b2_flat_toLine D

theorem a3b2_locallyOfFiniteType_aux
    {k : Type u} [Field k] {X : Scheme.{u}}
    {p : X ⟶ Spec (CommRingCat.of k)} {I : X.IdealSheafData} [IsLocallyNoetherian X]
    (D : A3b2Deformation k X p I) :
    LocallyOfFiniteType D.toX :=
  a3b2_locallyOfFiniteType_toX D

theorem a3b2_isNoetherian_aux
    {k : Type u} [Field k] {X : Scheme.{u}} [IsNoetherian X]
    {p : X ⟶ Spec (CommRingCat.of k)} {I : X.IdealSheafData} (D : A3b2Deformation k X p I) :
    IsNoetherian D.M :=
  a3b2_isNoetherian_M D

theorem a3b2_puncturedDense_aux
    {k : Type u} [Field k] {X : Scheme.{u}}
    {p : X ⟶ Spec (CommRingCat.of k)} {I : X.IdealSheafData} (D : A3b2Deformation k X p I) :
    IsSchemeTheoreticallyDominant (pullback.fst D.toLine (a3b2_punctured k)) :=
  a3b2_puncturedDense' D

theorem a3b2_subvariety_aux
    {k : Type u} [Field k] {X : Scheme.{u}}
    {p : X ⟶ Spec (CommRingCat.of k)} {I : X.IdealSheafData} (D : A3b2Deformation k X p I)
    (K : X.IdealSheafData)
    (DV : A3b2Deformation k K.subscheme (K.subschemeι ≫ p) (I.comap K.subschemeι)) :
    ∃ f : DV.M ⟶ D.M, IsClosedImmersion f ∧
      f ≫ D.toX = DV.toX ≫ K.subschemeι ∧ f ≫ D.toLine = DV.toLine :=
  ⟨a3b2_subMap D DV, a3b2_subMap_isClosedImmersion D DV, a3b2_subMap_toX D DV,
    a3b2_subMap_toLine D DV⟩

theorem a3b2_zeroFibre_components_finite_aux
    {k : Type u} [Field k] {X : Scheme.{u}} [IsNoetherian X]
    {p : X ⟶ Spec (CommRingCat.of k)} {I : X.IdealSheafData} (D : A3b2Deformation k X p I)
    (J : (a3b2_zeroFibre D).IdealSheafData) :
    (irreducibleComponents J.subscheme).Finite :=
  haveI := a3b2_zeroFibre_isNoetherian D
  a3b2_components_finite_of_isNoetherian J

theorem a3b2_zeroFibre_length_finite_aux
    {k : Type u} [Field k] {X : Scheme.{u}} [IsLocallyNoetherian X]
    {p : X ⟶ Spec (CommRingCat.of k)} {I : X.IdealSheafData} (D : A3b2Deformation k X p I)
    (J : (a3b2_zeroFibre D).IdealSheafData) :
    ∀ y ∈ genericPoints J.subscheme,
      Module.length (J.subscheme.presheaf.stalk y) (J.subscheme.presheaf.stalk y) ≠ ⊤ :=
  haveI := a3b2_zeroFibre_isLocallyNoetherian D
  a3b2_length_ne_top_of_isLocallyNoetherian J

theorem a3b2_specializePrime_eq_aux
    {k : Type u} [Field k] {X : Scheme.{u}} [IsNoetherian X]
    {p : X ⟶ Spec (CommRingCat.of k)} {I : X.IdealSheafData} (D : A3b2Deformation k X p I)
    (x : X)
    (DV : A3b2Deformation k (ccm3_primeIdeal X x).subscheme
      ((ccm3_primeIdeal X x).subschemeι ≫ p) (I.comap (ccm3_primeIdeal X x).subschemeι))
    (f : DV.M ⟶ D.M) (hX : f ≫ D.toX = DV.toX ≫ (ccm3_primeIdeal X x).subschemeι)
    (hL : f ≫ D.toLine = DV.toLine) :
    (∀ z : a3b2_zeroFibre DV,
      a3b2_specializePrime D x (a3b2_zeroFibre_components_finite_aux D _)
          (a3b2_zeroFibre_length_finite_aux D _) (a3b2_zeroFibreMap DV f hL z) =
        a3b2_idealCycle (⊥ : (a3b2_zeroFibre DV).IdealSheafData)
          (a3b2_zeroFibre_components_finite_aux DV ⊥)
          (a3b2_zeroFibre_length_finite_aux DV ⊥) z) ∧
      ∀ y : a3b2_zeroFibre D, y ∉ Set.range (a3b2_zeroFibreMap DV f hL) →
        a3b2_specializePrime D x (a3b2_zeroFibre_components_finite_aux D _)
          (a3b2_zeroFibre_length_finite_aux D _) y = 0 := by
  obtain ⟨hJ, hci⟩ := a3b2_zeroClosure_ker D x f hX hL
  exact a3b2_idealCycle_ker (a3b2_zeroFibreMap DV f hL) _ hJ _ _ _ _

end HodgeLean.Adapters
