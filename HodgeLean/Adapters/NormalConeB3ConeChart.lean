module

public import HodgeLean.Adapters.NormalConeB3LocRees
public import HodgeLean.Adapters.NormalConeB3ZeroFibre
public import HodgeLean.Adapters.NormalConeB2Spec

@[expose] public section

/-! # Diagonal cone coefficient: the cone of a subscheme family in the charts

For a family `DV` of a closed subscheme `K` along `I`, the map of zero fibres induced by the glued
closed immersion `a3b2_subMap` is, over an affine open `U` of `X`, the spectrum of the map of normal
cone rings `gr_{I(U)} Γ(X, U) → gr_{J} Γ(K, K ∩ U)` in the cone charts. Followed by the cone
embedding of `D`, it is the spectrum of `Sym(I(U)/I(U)²) → gr_{I(U)} Γ(X, U) → gr_J Γ(K, K ∩ U)`
followed by the chart of the normal bundle.
-/

noncomputable section
namespace HodgeLean.Adapters
open CategoryTheory Limits AlgebraicGeometry

universe u

variable {k : Type u} [Field k] {X : Scheme.{u}} {p : X ⟶ Spec (CommRingCat.of k)}
  {I : X.IdealSheafData} (D : A3b2Deformation k X p I) {K : X.IdealSheafData}
  (DV : A3b2Deformation k K.subscheme (K.subschemeι ≫ p) (I.comap K.subschemeι))

/-- The map of normal cone rings over an affine open, induced by the restriction to `K`. -/
abbrev a3b3_subGrMap (U : X.affineOpens) :
    a3cc3_normalConeRing (I.ideal U) →+*
      a3cc3_normalConeRing ((I.comap K.subschemeι).ideal (a3b2_subOpen K U)) :=
  a3b3_grMap (K.subschemeι.app U.1).hom (I.ideal U) _ (a3b2_comap_ideal K I U).ge

theorem a3b3_coneChart_inv_zeroFibreRestrict {X : Scheme.{u}} {p : X ⟶ Spec (CommRingCat.of k)}
    {I : X.IdealSheafData} (D : A3b2Deformation k X p I) (U : X.affineOpens) :
    (a3b3_coneChart D U).inv ≫ a3b2_zeroFibreRestrict D U =
      Spec.map (CommRingCat.ofHom (a3b2_coneQuotient (I.ideal U))) ≫ (D.chart U).inv := by
  rw [Iso.inv_comp_eq, ← Category.assoc, a3b3_coneChart_spec, Category.assoc, Iso.hom_inv_id,
    Category.comp_id]

/-- The zero fibre map of the glued closed immersion in the cone charts.
Source: Fulton, *Intersection Theory*, second edition, §5.2; theorems `a3b2_ι_subMap`,
`a3b3_coneChart_spec` and `a3b3_grMap_coneQuotient`. -/
theorem a3b3_zeroFibreMap_chart (U : X.affineOpens) :
    (a3b3_coneChart DV (a3b2_subOpen K U)).inv ≫ (a3b3_zeroOpen DV (a3b2_subOpen K U)).ι ≫
        a3b2_zeroFibreMap DV (a3b2_subMap D DV) (a3b2_subMap_toLine D DV) =
      Spec.map (CommRingCat.ofHom (a3b3_subGrMap (I := I) (K := K) U)) ≫ (a3b3_coneChart D U).inv ≫
        (a3b3_zeroOpen D U).ι := by
  have hfst : ((a3b3_coneChart DV (a3b2_subOpen K U)).inv ≫ (a3b3_zeroOpen DV (a3b2_subOpen K U)).ι ≫
        a3b2_zeroFibreMap DV (a3b2_subMap D DV) (a3b2_subMap_toLine D DV)) ≫
          pullback.fst D.toLine (a3b2_point k 0) =
      (Spec.map (CommRingCat.ofHom (a3b3_subGrMap (I := I) (K := K) U)) ≫ (a3b3_coneChart D U).inv ≫
        (a3b3_zeroOpen D U).ι) ≫ pullback.fst D.toLine (a3b2_point k 0) := by
    have e1 : a3b2_zeroFibreMap DV (a3b2_subMap D DV) (a3b2_subMap_toLine D DV) ≫
        pullback.fst D.toLine (a3b2_point k 0) =
        pullback.fst DV.toLine (a3b2_point k 0) ≫ a3b2_subMap D DV := pullback.lift_fst _ _ _
    simp only [Category.assoc, e1]
    rw [← morphismRestrict_ι_assoc, ← a3b2_zeroFibreRestrict, ← morphismRestrict_ι,
      ← a3b2_zeroFibreRestrict, a3b2_ι_subMap, ← Category.assoc,
      a3b3_coneChart_inv_zeroFibreRestrict, ← Category.assoc (a3b3_coneChart D U).inv,
      a3b3_coneChart_inv_zeroFibreRestrict, a3b2_subPiece, Category.assoc, Iso.inv_hom_id_assoc,
      ← Spec.map_comp_assoc, ← CommRingCat.ofHom_comp, Category.assoc (Spec.map _),
      ← Spec.map_comp_assoc, ← CommRingCat.ofHom_comp, a3b3_grMap_coneQuotient]
    rfl
  have : IsClosedImmersion (a3b2_point k 0) :=
    IsClosedImmersion.spec_of_surjective _ (fun c => ⟨Polynomial.C c, Polynomial.eval_C⟩)
  refine pullback.hom_ext hfst ?_
  rw [← cancel_mono (a3b2_point k 0)]
  simpa only [Category.assoc, pullback.condition] using congrArg (· ≫ D.toLine) hfst

end HodgeLean.Adapters
