module

public import HodgeLean.Adapters.NormalConeB3Defs
public import HodgeLean.Adapters.NormalConeB3Local
public import HodgeLean.Adapters.NormalConeB3Regular
public import HodgeLean.Adapters.NormalConeB3Tangent
public import HodgeLean.Adapters.NormalConeB3Diagonal
public import HodgeLean.Adapters.NormalConeB3Embed
public import HodgeLean.Adapters.NormalConeB3ZeroFibre
public import HodgeLean.Adapters.NormalConeB3TangentIso
public import HodgeLean.Adapters.NormalConeB3TorLength
public import HodgeLean.Adapters.NormalConeB3VectorBundle
public import HodgeLean.Adapters.NormalConeB3Support
public import HodgeLean.Adapters.NormalConeB3Gysin
public import HodgeLean.Adapters.IntersectionProductSerreVanishing
public import HodgeLean.Adapters.NormalConeB3Coeff

@[expose] public section

/-! # Diagonal cone coefficient: proof obligations -/

noncomputable section
namespace HodgeLean.Adapters
open CategoryTheory Limits AlgebraicGeometry

universe u

theorem a3b3_normalDiagram_coequifibered_aux
    (X : Scheme.{u}) (I : X.IdealSheafData) :
    (a3b3_normalDiagramMap X I).Coequifibered :=
  a3b3_normalDiagramMap_coequifibered X I

theorem a3b3_normalBundle_isNoetherian_aux
    (X : Scheme.{u}) [IsNoetherian X] (I : X.IdealSheafData)
    (H : (a3b3_normalDiagramMap X I).Coequifibered) :
    IsNoetherian (a3b3_normalBundle X I H) :=
  a3b3_normalBundle_isNoetherian_of X I H

theorem a3b3_conormalAlg_regular_aux
    (R : Type u) [CommRing R] (rs : List R) (hreg : RingTheory.Sequence.IsRegular R rs) :
    ∃ e : MvPolynomial (Fin rs.length) (R ⧸ Ideal.ofList rs) ≃+*
        a3b3_conormalAlg (Ideal.ofList rs),
      (∀ j : Fin rs.length, e (MvPolynomial.X j) =
        a3b3_conormalι (Ideal.ofList rs) ⟨rs.get j, Ideal.subset_span (List.get_mem rs j)⟩) ∧
      ∀ r : R, e (MvPolynomial.C (Ideal.Quotient.mk _ r)) = algebraMap R _ r :=
  a3b3_conormalAlg_regular_of rs hreg

theorem a3b3_diagonal_locallyRegular_aux
    {k : Type u} [Field k] {Y : Scheme.{u}} (p : Y ⟶ Spec (CommRingCat.of k)) [Smooth p]
    [IsSeparated p] :
    ∀ x : (pullback p p : Scheme.{u}), ∃ U : (pullback p p : Scheme.{u}).affineOpens, x ∈ U.1 ∧
      ((a3b3_diagonalIdeal p).ideal U = ⊤ ∨ ∃ rs : List Γ((pullback p p : Scheme.{u}), U.1),
        RingTheory.Sequence.IsRegular Γ((pullback p p : Scheme.{u}), U.1) rs ∧
          (a3b3_diagonalIdeal p).ideal U = Ideal.ofList rs) :=
  a3b3_diagonal_locallyRegular_of p

theorem a3b3_coneEmbedding_aux
    {k : Type u} [Field k] {X : Scheme.{u}} {p : X ⟶ Spec (CommRingCat.of k)}
    {I : X.IdealSheafData} (D : A3b2Deformation k X p I) :
    ∃ e : a3b2_zeroFibre D ⟶ a3b3_normalBundle X I (a3b3_normalDiagram_coequifibered_aux X I),
      IsClosedImmersion e ∧
      e ≫ a3b3_normalBundleProj X I (a3b3_normalDiagram_coequifibered_aux X I) =
        pullback.fst D.toLine (a3b2_point k 0) ≫ D.toX ∧
      ∀ U : X.affineOpens,
        ∃ g : ((pullback.fst D.toLine (a3b2_point k 0)) ⁻¹ᵁ (D.toX ⁻¹ᵁ U.1)).toScheme ⟶
            Spec (CommRingCat.of (a3cc3_normalConeRing (I.ideal U))),
          g ≫ Spec.map (CommRingCat.ofHom (a3b2_coneQuotient (I.ideal U))) =
            a3b2_zeroFibreRestrict D U ≫ (D.chart U).hom ∧
          ((pullback.fst D.toLine (a3b2_point k 0)) ⁻¹ᵁ (D.toX ⁻¹ᵁ U.1)).ι ≫ e =
            g ≫ Spec.map (CommRingCat.ofHom (a3b3_conormalToCone (I.ideal U))) ≫
              a3b3_normalChart X I (a3b3_normalDiagram_coequifibered_aux X I) U :=
  ⟨a3b3_coneEmbed D _, a3b3_coneEmbed_isClosedImmersion D _, a3b3_coneEmbed_proj D _,
    fun U => ⟨(a3b3_coneChart D U).hom, a3b3_coneChart_spec D U, a3b3_ι_coneEmbed D _ U⟩⟩

theorem a3b3_zeroFibre_normalBundle_aux
    {k : Type u} [Field k] {Y : Scheme.{u}} {p : Y ⟶ Spec (CommRingCat.of k)} [Smooth p]
    [IsSeparated p]
    (D : A3b2Deformation k (pullback p p : Scheme.{u}) (pullback.fst p p ≫ p)
      (a3b3_diagonalIdeal p))
    (e : a3b2_zeroFibre D ⟶
      a3b3_normalBundle (pullback p p : Scheme.{u}) (a3b3_diagonalIdeal p)
        (a3b3_normalDiagram_coequifibered_aux
          (pullback p p : Scheme.{u}) (a3b3_diagonalIdeal p)))
    (he : ∀ U : (pullback p p : Scheme.{u}).affineOpens,
      ∃ g : ((pullback.fst D.toLine (a3b2_point k 0)) ⁻¹ᵁ (D.toX ⁻¹ᵁ U.1)).toScheme ⟶
          Spec (CommRingCat.of (a3cc3_normalConeRing ((a3b3_diagonalIdeal p).ideal U))),
        g ≫ Spec.map (CommRingCat.ofHom (a3b2_coneQuotient ((a3b3_diagonalIdeal p).ideal U))) =
          a3b2_zeroFibreRestrict D U ≫ (D.chart U).hom ∧
        ((pullback.fst D.toLine (a3b2_point k 0)) ⁻¹ᵁ (D.toX ⁻¹ᵁ U.1)).ι ≫ e =
          g ≫ Spec.map (CommRingCat.ofHom
              (a3b3_conormalToCone ((a3b3_diagonalIdeal p).ideal U))) ≫
            a3b3_normalChart (pullback p p : Scheme.{u}) (a3b3_diagonalIdeal p)
              (a3b3_normalDiagram_coequifibered_aux
          (pullback p p : Scheme.{u}) (a3b3_diagonalIdeal p)) U) :
    IsIso e := by
  rw [a3b3_eq_coneEmbed D _ e he]
  refine a3b3_coneEmbed_isIso D _ fun x => ?_
  obtain ⟨U, hx, h⟩ := a3b3_diagonal_locallyRegular_aux p x
  refine ⟨U, hx, ?_⟩
  rcases h with h | ⟨rs, hrs, h⟩
  · exact a3b3_conormalToCone_injective_of_top _ h
  · rw [h]
    exact a3b3_conormalToCone_injective_of_regular rs hrs

theorem a3b3_coneCycle_support_aux
    {k : Type u} [Field k] {Y : Scheme.{u}} {p : Y ⟶ Spec (CommRingCat.of k)} [IsIntegral Y]
    [IsNoetherian Y] [Smooth p] [IsSeparated p]
    (D : A3b2Deformation k (pullback p p : Scheme.{u}) (pullback.fst p p ≫ p)
      (a3b3_diagonalIdeal p))
    (u v : Y) (hpr : a3i_MeetProperly Y u v)
    (DV : A3b2Deformation k (a3b3_productIdeal p u v).subscheme
      ((a3b3_productIdeal p u v).subschemeι ≫ pullback.fst p p ≫ p)
      ((a3b3_diagonalIdeal p).comap (a3b3_productIdeal p u v).subschemeι))
    (f : DV.M ⟶ D.M) (hf : IsClosedImmersion f)
    (hX : f ≫ D.toX = DV.toX ≫ (a3b3_productIdeal p u v).subschemeι)
    (hL : f ≫ D.toLine = DV.toLine)
    (e : a3b2_zeroFibre D ⟶
      a3b3_normalBundle (pullback p p : Scheme.{u}) (a3b3_diagonalIdeal p)
        (a3b3_normalDiagram_coequifibered_aux
          (pullback p p : Scheme.{u}) (a3b3_diagonalIdeal p)))
    (he : ∀ U : (pullback p p : Scheme.{u}).affineOpens,
      ∃ g : ((pullback.fst D.toLine (a3b2_point k 0)) ⁻¹ᵁ (D.toX ⁻¹ᵁ U.1)).toScheme ⟶
          Spec (CommRingCat.of (a3cc3_normalConeRing ((a3b3_diagonalIdeal p).ideal U))),
        g ≫ Spec.map (CommRingCat.ofHom (a3b2_coneQuotient ((a3b3_diagonalIdeal p).ideal U))) =
          a3b2_zeroFibreRestrict D U ≫ (D.chart U).hom ∧
        ((pullback.fst D.toLine (a3b2_point k 0)) ⁻¹ᵁ (D.toX ⁻¹ᵁ U.1)).ι ≫ e =
          g ≫ Spec.map (CommRingCat.ofHom
              (a3b3_conormalToCone ((a3b3_diagonalIdeal p).ideal U))) ≫
            a3b3_normalChart (pullback p p : Scheme.{u}) (a3b3_diagonalIdeal p)
              (a3b3_normalDiagram_coequifibered_aux
          (pullback p p : Scheme.{u}) (a3b3_diagonalIdeal p)) U) :
    ∀ η : a3b3_normalBundle (pullback p p : Scheme.{u}) (a3b3_diagonalIdeal p)
        (a3b3_normalDiagram_coequifibered_aux
          (pullback p p : Scheme.{u}) (a3b3_diagonalIdeal p)),
      a3b3_imageCycle (a3b2_zeroFibreMap DV f hL ≫ e)
        (a3b3_normalBundle_isNoetherian_aux (pullback p p : Scheme.{u})
          (a3b3_diagonalIdeal p) _) η ≠ 0 →
      ∃ w : (ccm3_primeIdeal Y u ⊔ ccm3_primeIdeal Y v).subscheme,
        closure ({w} : Set (ccm3_primeIdeal Y u ⊔ ccm3_primeIdeal Y v).subscheme) ∈
          irreducibleComponents (ccm3_primeIdeal Y u ⊔ ccm3_primeIdeal Y v).subscheme ∧
        closure ({η} : Set _) =
          (a3b3_normalBundleProj (pullback p p : Scheme.{u}) (a3b3_diagonalIdeal p)
        (a3b3_normalDiagram_coequifibered_aux
          (pullback p p : Scheme.{u}) (a3b3_diagonalIdeal p))) ⁻¹'
            closure {(pullback.diagonal p
              ((ccm3_primeIdeal Y u ⊔ ccm3_primeIdeal Y v).subschemeι w))} :=
  a3b3_coneCycle_support_of _ _ D u v hpr DV f hf hX hL e he

theorem a3b3_fullPreimageCoeff_eq_diagonalEuler_aux
    {k : Type u} [Field k] {Y : Scheme.{u}} {p : Y ⟶ Spec (CommRingCat.of k)} [IsIntegral Y]
    [IsNoetherian Y] [Smooth p] [IsSeparated p]
    (D : A3b2Deformation k (pullback p p : Scheme.{u}) (pullback.fst p p ≫ p)
      (a3b3_diagonalIdeal p))
    (u v : Y) (hpr : a3i_MeetProperly Y u v)
    (DV : A3b2Deformation k (a3b3_productIdeal p u v).subscheme
      ((a3b3_productIdeal p u v).subschemeι ≫ pullback.fst p p ≫ p)
      ((a3b3_diagonalIdeal p).comap (a3b3_productIdeal p u v).subschemeι))
    (f : DV.M ⟶ D.M) (hf : IsClosedImmersion f)
    (hX : f ≫ D.toX = DV.toX ≫ (a3b3_productIdeal p u v).subschemeι)
    (hL : f ≫ D.toLine = DV.toLine)
    (e : a3b2_zeroFibre D ⟶
      a3b3_normalBundle (pullback p p : Scheme.{u}) (a3b3_diagonalIdeal p)
        (a3b3_normalDiagram_coequifibered_aux
          (pullback p p : Scheme.{u}) (a3b3_diagonalIdeal p)))
    (he : ∀ U : (pullback p p : Scheme.{u}).affineOpens,
      ∃ g : ((pullback.fst D.toLine (a3b2_point k 0)) ⁻¹ᵁ (D.toX ⁻¹ᵁ U.1)).toScheme ⟶
          Spec (CommRingCat.of (a3cc3_normalConeRing ((a3b3_diagonalIdeal p).ideal U))),
        g ≫ Spec.map (CommRingCat.ofHom (a3b2_coneQuotient ((a3b3_diagonalIdeal p).ideal U))) =
          a3b2_zeroFibreRestrict D U ≫ (D.chart U).hom ∧
        ((pullback.fst D.toLine (a3b2_point k 0)) ⁻¹ᵁ (D.toX ⁻¹ᵁ U.1)).ι ≫ e =
          g ≫ Spec.map (CommRingCat.ofHom
              (a3b3_conormalToCone ((a3b3_diagonalIdeal p).ideal U))) ≫
            a3b3_normalChart (pullback p p : Scheme.{u}) (a3b3_diagonalIdeal p)
              (a3b3_normalDiagram_coequifibered_aux
          (pullback p p : Scheme.{u}) (a3b3_diagonalIdeal p)) U)
    (w : (ccm3_primeIdeal Y u ⊔ ccm3_primeIdeal Y v).subscheme)
    (hw : closure ({w} : Set (ccm3_primeIdeal Y u ⊔ ccm3_primeIdeal Y v).subscheme) ∈
      irreducibleComponents (ccm3_primeIdeal Y u ⊔ ccm3_primeIdeal Y v).subscheme)
    (z : Y) (hz : (ccm3_primeIdeal Y u ⊔ ccm3_primeIdeal Y v).subschemeι w = z) :
    (∀ i : ℕ, Module.length (a3b3_diagonalStalk p z)
      (((Tor (ModuleCat.{u} (a3b3_diagonalStalk p z)) i).obj
        (a3b3_productStalkQuot p u v z)).obj (a3b3_diagonalStalkQuot p z)) ≠ ⊤) ∧
    ∀ m : ℕ, (Order.coheight z).toNat ≤ m →
      a3b3_fullPreimageCoeff
          (a3b3_normalBundleProj (pullback p p : Scheme.{u}) (a3b3_diagonalIdeal p)
        (a3b3_normalDiagram_coequifibered_aux
          (pullback p p : Scheme.{u}) (a3b3_diagonalIdeal p)))
          (a3b3_imageCycle (a3b2_zeroFibreMap DV f hL ≫ e)
        (a3b3_normalBundle_isNoetherian_aux (pullback p p : Scheme.{u})
          (a3b3_diagonalIdeal p) _))
          (pullback.diagonal p z) =
        a3s_chi m (a3b3_productStalkQuot p u v z) (a3b3_diagonalStalkQuot p z) :=
  a3b3_fullPreimageCoeff_eq_diagonalEuler_of _ _ D u v DV f hf hX hL e he w hw z hz

theorem a3b3_diagonalTor_length_aux
    {k : Type u} [Field k] {Y : Scheme.{u}} (p : Y ⟶ Spec (CommRingCat.of k)) [IsSeparated p]
    (u v z : Y) (i : ℕ) :
    Module.length (a3b3_diagonalStalk p z)
        (((Tor (ModuleCat.{u} (a3b3_diagonalStalk p z)) i).obj
          (a3b3_productStalkQuot p u v z)).obj (a3b3_diagonalStalkQuot p z)) =
      Module.length (Y.presheaf.stalk z) (a3i_torModule Y z u v i) :=
  a3b3_diagonalTor_length_of p u v z i

theorem a3b3_tangentDiagram_coequifibered_aux
    {k : Type u} [Field k] {Y : Scheme.{u}} (p : Y ⟶ Spec (CommRingCat.of k)) :
    (a3b3_tangentDiagramMap p).Coequifibered :=
  a3b3_tangentDiagramMap_coequifibered p

theorem a3b3_tangentBundle_normalBundle_aux
    {k : Type u} [Field k] {Y : Scheme.{u}} (p : Y ⟶ Spec (CommRingCat.of k)) [Smooth p]
    [IsSeparated p] :
    ∃ e : a3b3_tangentBundle p (a3b3_tangentDiagram_coequifibered_aux p) ≅
        a3b3_normalBundle (pullback p p : Scheme.{u}) (a3b3_diagonalIdeal p)
          (a3b3_normalDiagram_coequifibered_aux (pullback p p : Scheme.{u}) (a3b3_diagonalIdeal p)),
      e.hom ≫ a3b3_normalBundleProj (pullback p p : Scheme.{u}) (a3b3_diagonalIdeal p)
          (a3b3_normalDiagram_coequifibered_aux (pullback p p : Scheme.{u}) (a3b3_diagonalIdeal p)) =
        a3b3_tangentBundleProj p (a3b3_tangentDiagram_coequifibered_aux p) ≫
          pullback.diagonal p ∧
      ∀ (U : Y.affineOpens) (W : (pullback p p : Scheme.{u}).affineOpens)
        (hW : W.1 = pullback.fst p p ⁻¹ᵁ U.1 ⊓ pullback.snd p p ⁻¹ᵁ U.1),
        a3b3_normalChart (pullback p p : Scheme.{u}) (a3b3_diagonalIdeal p)
            (a3b3_normalDiagram_coequifibered_aux (pullback p p : Scheme.{u})
              (a3b3_diagonalIdeal p)) W ≫ e.inv =
          Spec.map (CommRingCat.ofHom (a3b3_conormalMap (a3b3_tangentToProduct p U.1 W.1 hW) _ _
              (a3b3_tangentToProduct_map_le p U.1 W hW))) ≫
            a3b3_tangentChart p (a3b3_tangentDiagram_coequifibered_aux p) U := by
  have := a3b3_tanToNormal_isIso p (a3b3_tangentDiagram_coequifibered_aux p)
    (a3b3_normalDiagram_coequifibered_aux (pullback p p : Scheme.{u}) (a3b3_diagonalIdeal p))
  refine ⟨asIso (a3b3_tanToNormal p _ _), a3b3_tanToNormal_proj p _ _, fun U W hW => ?_⟩
  obtain rfl : W = a3b3_prodOpen p U := Subtype.ext hW
  exact a3b3_normalChart_tanToNormal_inv p _ _ U

theorem a3b3_normalBundle_isVectorBundle_aux
    {k : Type u} [Field k] {Y : Scheme.{u}} (p : Y ⟶ Spec (CommRingCat.of k)) [IsIntegral Y]
    [Smooth p] [IsSeparated p] :
    ∃ q : a3b3_normalBundle (pullback p p : Scheme.{u}) (a3b3_diagonalIdeal p)
        (a3b3_normalDiagram_coequifibered_aux (pullback p p : Scheme.{u}) (a3b3_diagonalIdeal p)) ⟶
        Y,
      q ≫ pullback.diagonal p =
        a3b3_normalBundleProj (pullback p p : Scheme.{u}) (a3b3_diagonalIdeal p)
          (a3b3_normalDiagram_coequifibered_aux (pullback p p : Scheme.{u})
            (a3b3_diagonalIdeal p)) ∧
      a3b3_IsVectorBundle q (Order.height (genericPoint Y)).toNat ∧ Flat q :=
  a3b3_normalBundle_isVectorBundle_of p _

theorem a3b3_coneCycle_zeroSectionGysin_aux
    {k : Type u} [Field k] {Y : Scheme.{u}} {p : Y ⟶ Spec (CommRingCat.of k)} [IsIntegral Y]
    [IsNoetherian Y] [Smooth p] [IsSeparated p]
    (D : A3b2Deformation k (pullback p p : Scheme.{u}) (pullback.fst p p ≫ p)
      (a3b3_diagonalIdeal p))
    (u v : Y) (hpr : a3i_MeetProperly Y u v)
    (DV : A3b2Deformation k (a3b3_productIdeal p u v).subscheme
      ((a3b3_productIdeal p u v).subschemeι ≫ pullback.fst p p ≫ p)
      ((a3b3_diagonalIdeal p).comap (a3b3_productIdeal p u v).subschemeι))
    (f : DV.M ⟶ D.M) (hf : IsClosedImmersion f)
    (hX : f ≫ D.toX = DV.toX ≫ (a3b3_productIdeal p u v).subschemeι)
    (hL : f ≫ D.toLine = DV.toLine)
    (e : a3b2_zeroFibre D ⟶
      a3b3_normalBundle (pullback p p : Scheme.{u}) (a3b3_diagonalIdeal p)
        (a3b3_normalDiagram_coequifibered_aux
          (pullback p p : Scheme.{u}) (a3b3_diagonalIdeal p)))
    (he : ∀ U : (pullback p p : Scheme.{u}).affineOpens,
      ∃ g : ((pullback.fst D.toLine (a3b2_point k 0)) ⁻¹ᵁ (D.toX ⁻¹ᵁ U.1)).toScheme ⟶
          Spec (CommRingCat.of (a3cc3_normalConeRing ((a3b3_diagonalIdeal p).ideal U))),
        g ≫ Spec.map (CommRingCat.ofHom (a3b2_coneQuotient ((a3b3_diagonalIdeal p).ideal U))) =
          a3b2_zeroFibreRestrict D U ≫ (D.chart U).hom ∧
        ((pullback.fst D.toLine (a3b2_point k 0)) ⁻¹ᵁ (D.toX ⁻¹ᵁ U.1)).ι ≫ e =
          g ≫ Spec.map (CommRingCat.ofHom
              (a3b3_conormalToCone ((a3b3_diagonalIdeal p).ideal U))) ≫
            a3b3_normalChart (pullback p p : Scheme.{u}) (a3b3_diagonalIdeal p)
              (a3b3_normalDiagram_coequifibered_aux
          (pullback p p : Scheme.{u}) (a3b3_diagonalIdeal p)) U) :
    ∃ (q : a3b3_normalBundle (pullback p p : Scheme.{u}) (a3b3_diagonalIdeal p)
          (a3b3_normalDiagram_coequifibered_aux (pullback p p : Scheme.{u}) (a3b3_diagonalIdeal p)) ⟶ Y)
        (γ : AlgebraicCycle Y ℚ) (d : ℕ),
      q ≫ pullback.diagonal p =
        a3b3_normalBundleProj (pullback p p : Scheme.{u}) (a3b3_diagonalIdeal p)
          (a3b3_normalDiagram_coequifibered_aux (pullback p p : Scheme.{u}) (a3b3_diagonalIdeal p)) ∧
      (∀ y : Y, γ y =
        a3b3_fullPreimageCoeff
          (a3b3_normalBundleProj (pullback p p : Scheme.{u}) (a3b3_diagonalIdeal p)
          (a3b3_normalDiagram_coequifibered_aux (pullback p p : Scheme.{u}) (a3b3_diagonalIdeal p)))
          (a3b3_imageCycle (a3b2_zeroFibreMap DV f hL ≫ e)
          (a3b3_normalBundle_isNoetherian_aux (pullback p p : Scheme.{u})
            (a3b3_diagonalIdeal p) _))
          (pullback.diagonal p y)) ∧
      a3b3_IsZeroSectionGysin q
        (a3b3_normalBundle_isNoetherian_aux (pullback p p : Scheme.{u})
          (a3b3_diagonalIdeal p) _).toIsLocallyNoetherian
        d (Order.height (genericPoint Y)).toNat
        (a3b3_imageCycle (a3b2_zeroFibreMap DV f hL ≫ e)
          (a3b3_normalBundle_isNoetherian_aux (pullback p p : Scheme.{u})
            (a3b3_diagonalIdeal p) _)) γ :=
  a3b3_coneCycle_zeroSectionGysin_of _ _ D u v hpr DV f hf hX hL e he

end HodgeLean.Adapters
