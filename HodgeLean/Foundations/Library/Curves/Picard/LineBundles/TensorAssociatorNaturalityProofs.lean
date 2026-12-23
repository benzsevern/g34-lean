module

public import HodgeLean.Foundations.Library.Curves.Picard.LineBundles.TensorAssociativity
import HodgeLean.Foundations.Library.Curves.Picard.LineBundles.TensorFrameSections
import HodgeLean.Foundations.Library.Curves.Picard.LineBundles.MatchingProductFrames

/-! # Naturality of the actual line tensor associator -/

public noncomputable section

open AlgebraicGeometry CategoryTheory

namespace HodgeLean.Foundations.Curves.Picard.LineBundles

variable {X : Scheme}

private theorem coordinate_transport {c d : Cocycle X} (e : c = d)
    (U : X.Opens) (j : c.I) (h : U ≤ c.opens j) (s : Matching c U) :
    Matching.coordinate (c := d) (cast (congrArg Cocycle.I e) j) (by cases e; exact h)
      ((eqToIso (congrArg Matching.sheaf e)).hom.app U s) =
        Matching.coordinate j h s := by
  subst d
  rfl

private theorem productAssociator_app_product (c d e : Cocycle X) (U : X.Opens)
    (i : c.I) (j : d.I) (k : e.I)
    (hi : U ≤ c.opens i) (hj : U ≤ d.opens j) (hk : U ≤ e.opens k)
    (s : Matching c U) (t : Matching d U) (v : Matching e U) :
    (Matching.productAssociator c d e).hom.app U (Matching.product (Matching.product s t) v) =
      Matching.product s (Matching.product t v) := by
  let h : U ≤ (c.product (d.product e)).opens (i, j, k) :=
    le_inf hi (le_inf hj hk)
  apply (Matching.coordinateEquiv (i, j, k) h).injective
  let a := ((c.product d).product e)
  let σ := (Equiv.prodAssoc c.I d.I e.I).symm
  let w : Matching a U := Matching.product (Matching.product s t) v
  let h' : U ≤ (a.reindex σ).opens (i, j, k) := le_inf (le_inf hi hj) hk
  have ht := coordinate_transport (Cocycle.product_assoc c d e) U (i, j, k) h'
    ((Matching.reindexIso a σ).hom.app U w)
  change Matching.coordinate (i, j, k) h
      ((eqToIso (congrArg Matching.sheaf (Cocycle.product_assoc c d e))).hom.app U
        ((Matching.reindexIso a σ).hom.app U w)) =
    Matching.coordinate (i, j, k) h' ((Matching.reindexIso a σ).hom.app U w) at ht
  change Matching.coordinate (i, j, k) h
      ((eqToIso (congrArg Matching.sheaf (Cocycle.product_assoc c d e))).hom.app U
        ((Matching.reindexIso a σ).hom.app U w)) =
    Matching.coordinate (i, j, k) h (Matching.product s (Matching.product t v))
  rw [ht]
  change Matching.coordinate ((i, j), k) (le_inf (le_inf hi hj) hk)
    (Matching.product (Matching.product s t) v) =
      Matching.coordinate (i, j, k) h (Matching.product s (Matching.product t v))
  have hl := Matching.product_coordinate (c := c.product d) (d := e) (V := U)
    (i, j) k (le_inf (le_inf hi hj) hk) (Matching.product s t) v
  have hl' := Matching.product_coordinate (c := c) (d := d) (V := U) i j (le_inf hi hj) s t
  have hr := Matching.product_coordinate (c := c) (d := d.product e) (V := U)
    i (j, k) h s (Matching.product t v)
  have hr' := Matching.product_coordinate (c := d) (d := e) (V := U) j k (le_inf hj hk) t v
  exact hl.trans ((congrArg (· * Matching.coordinate k hk v) hl').trans
    ((mul_assoc _ _ _).trans ((congrArg (Matching.coordinate i hi s * ·) hr').symm.trans hr.symm)))

private theorem tensorAssociator_app_tensorSection (L M N : Line X) (U : X.Opens)
    (i : L.frameCover.I) (j : M.frameCover.I) (k : N.frameCover.I)
    (hi : U ≤ L.frameCover.opens i) (hj : U ≤ M.frameCover.opens j)
    (hk : U ≤ N.frameCover.opens k) (s : Γ(L.module, U)) (t : Γ(M.module, U))
    (v : Γ(N.module, U)) :
    (L.tensorAssociator M N).hom.app U
        (tensorSection (tensor L.module M.module) N.module U
          (tensorSection L.module M.module U s t) v) =
      tensorSection L.module (tensor M.module N.module) U s
        (tensorSection M.module N.module U t v) := by
  let c := L.frameCover.cocycle
  let d := M.frameCover.cocycle
  let e := N.frameCover.cocycle
  let source := tensorIso (tensorMatchingIso L M) N.frameCover.matchingIso ≪≫
    Matching.productIso (c.product d) e
  let into := tensorIso L.frameCover.matchingIso (tensorMatchingIso M N) ≪≫
    Matching.productIso c (d.product e)
  let E := SheafOfModules.evaluation (R := X.ringCatSheaf) (Opposite.op U)
  apply (ConcreteCategory.bijective_of_isIso (E.mapIso into).hom).injective
  let a := tensorSection (tensor L.module M.module) N.module U
    (tensorSection L.module M.module U s t) v
  have he : (L.tensorAssociator M N).hom ≫ into.hom =
      source.hom ≫ (Matching.productAssociator c d e).hom := by
    simp only [Line.tensorAssociator, source, into, c, d, e, Iso.trans_hom, Iso.symm_hom,
      Category.assoc, Iso.inv_hom_id_assoc, Iso.inv_hom_id, Category.comp_id]
  have ha := congrArg (fun f => f.app U a) he
  change into.hom.app U ((L.tensorAssociator M N).hom.app U a) =
    into.hom.app U (tensorSection L.module (tensor M.module N.module) U s
      (tensorSection M.module N.module U t v))
  rw [show into.hom.app U ((L.tensorAssociator M N).hom.app U a) =
      (Matching.productAssociator c d e).hom.app U (source.hom.app U a) from ha]
  change (Matching.productAssociator c d e).hom.app U
    ((Matching.productHom (c.product d) e).app U
      ((tensorMap (tensorMatchingIso L M).hom N.frameCover.matchingIso.hom).app U a)) =
    (Matching.productHom c (d.product e)).app U
      ((tensorMap L.frameCover.matchingIso.hom (tensorMatchingIso M N).hom).app U _)
  dsimp only [a]
  rw [tensorMap_section, tensorMap_section, Matching.productHom_section,
    Matching.productHom_section]
  change (Matching.productAssociator c d e).hom.app U
    (Matching.product ((tensorFrameIso L.frameCover M.frameCover).hom.app U
      (tensorSection L.module M.module U s t)) (N.frameCover.matchingIso.hom.app U v)) =
    Matching.product (L.frameCover.matchingIso.hom.app U s)
      ((tensorFrameIso M.frameCover N.frameCover).hom.app U (tensorSection M.module N.module U t v))
  rw [tensorFrameIso_section, tensorFrameIso_section, FrameCover.matchingIso_hom_app,
    FrameCover.matchingIso_hom_app]
  exact productAssociator_app_product c d e U i j k hi hj hk _ _ _

set_option maxHeartbeats 400000 in
private theorem tensorSection_exists_in_chart (L M : Line X) (U : X.Opens)
    (i : L.frameCover.I) (j : M.frameCover.I)
    (hi : U ≤ L.frameCover.opens i) (hj : U ≤ M.frameCover.opens j)
    (w : Γ(tensor L.module M.module, U)) :
    ∃ s t, tensorSection L.module M.module U s t = w := by
  let c := L.frameCover.cocycle
  let d := M.frameCover.cocycle
  let F := tensorFrameIso L.frameCover M.frameCover
  let h : U ≤ (c.product d).opens (i, j) := le_inf hi hj
  let a := Matching.coordinate (i, j) h (F.hom.app U w)
  let s := Matching.chartSection (c := c) i hi a
  let t := Matching.chartSection (c := d) j hj 1
  let E := SheafOfModules.evaluation (R := X.ringCatSheaf) (Opposite.op U)
  refine ⟨L.frameCover.matchingIso.inv.app U s, M.frameCover.matchingIso.inv.app U t, ?_⟩
  apply (ConcreteCategory.bijective_of_isIso (E.mapIso F).hom).injective
  apply (Matching.coordinateEquiv (i, j) h).injective
  have hs := congrArg (fun f => f.app U s) L.frameCover.matchingIso.inv_hom_id
  have ht := congrArg (fun f => f.app U t) M.frameCover.matchingIso.inv_hom_id
  change L.frameCover.matchingIso.hom.app U (L.frameCover.matchingIso.inv.app U s) = s at hs
  change M.frameCover.matchingIso.hom.app U (M.frameCover.matchingIso.inv.app U t) = t at ht
  change Matching.coordinate (i, j) h
    ((Matching.productHom c d).app U ((tensorMap L.frameCover.matchingIso.hom
      M.frameCover.matchingIso.hom).app U (tensorSection L.module M.module U _ _))) = a
  rw [tensorMap_section, hs, ht]
  rw [Matching.productHom_section c d U s t]
  refine (Matching.product_coordinate (c := c) (d := d) (V := U) i j h s t).trans ?_
  have hs' : Matching.coordinate i hi s = a :=
    Matching.coordinate_chartSection (c := c) i hi a
  have ht' : Matching.coordinate j hj t = 1 :=
    Matching.coordinate_chartSection (c := d) j hj 1
  exact (congrArg₂ (· * ·) hs' ht').trans (mul_one a)

local notation "tensorModule" => HodgeLean.Foundations.Curves.Picard.LineBundles.tensor

/-- The actual associator is natural in the first line module. -/
theorem Line.tensorAssociator_naturality_left (L L' M N : Line X)
    (f : L.module ⟶ L'.module) :
    tensorMap (tensorMap f (𝟙 M.module)) (𝟙 N.module) ≫ (L'.tensorAssociator M N).hom =
      (L.tensorAssociator M N).hom ≫ tensorMap f (𝟙 (tensorModule M.module N.module)) := by
  apply tensor_hom_ext
  intro U s v
  let T := tensorModule L'.module (tensorModule M.module N.module)
  apply TopCat.Presheaf.section_ext
    (⟨T.presheaf, T.isSheaf⟩ : TopCat.Sheaf AddCommGrpCat (TopCat.of X)) U
  intro x hx
  let W := U ⊓ (L.frameCover.opens x ⊓ (L'.frameCover.opens x ⊓
    (M.frameCover.opens x ⊓ N.frameCover.opens x)))
  have hL : x ∈ L.frameCover.opens x := (L.trivial x).choose_spec.1
  have hL' : x ∈ L'.frameCover.opens x := (L'.trivial x).choose_spec.1
  have hM : x ∈ M.frameCover.opens x := (M.trivial x).choose_spec.1
  have hN : x ∈ N.frameCover.opens x := (N.trivial x).choose_spec.1
  have hxW : x ∈ W := ⟨hx, hL, hL', hM, hN⟩
  have hWU : W ≤ U := inf_le_left
  have hWL : W ≤ L.frameCover.opens x := inf_le_right.trans inf_le_left
  have hWL' : W ≤ L'.frameCover.opens x := inf_le_right.trans
    (inf_le_right.trans inf_le_left)
  have hWM : W ≤ M.frameCover.opens x := inf_le_right.trans
    (inf_le_right.trans (inf_le_right.trans inf_le_left))
  have hWN : W ≤ N.frameCover.opens x := inf_le_right.trans
    (inf_le_right.trans (inf_le_right.trans inf_le_right))
  let p := homOfLE hWU
  rw [← TopCat.Presheaf.germ_res_apply T.presheaf p x hxW,
    ← TopCat.Presheaf.germ_res_apply T.presheaf p x hxW]
  apply congrArg (T.presheaf.germ W x hxW)
  let f₁ := tensorMap (tensorMap f (𝟙 M.module)) (𝟙 N.module) ≫
    (L'.tensorAssociator M N).hom
  let f₂ := (L.tensorAssociator M N).hom ≫ tensorMap f (𝟙 (tensorModule M.module N.module))
  let z := tensorSection (tensorModule L.module M.module) N.module U s v
  have hn₁ := PresheafOfModules.naturality_apply f₁.val p.op z
  have hn₂ := PresheafOfModules.naturality_apply f₂.val p.op z
  change T.val.map p.op (f₁.val.app _ z) = T.val.map p.op (f₂.val.app _ z)
  rw [← hn₁, ← hn₂]
  change f₁.app W ((tensorModule (tensorModule L.module M.module) N.module).presheaf.map p.op z) =
    f₂.app W ((tensorModule (tensorModule L.module M.module) N.module).presheaf.map p.op z)
  dsimp only [z]
  rw [tensorSection_restrict]
  obtain ⟨sL, sM, hs⟩ := tensorSection_exists_in_chart L M W x x hWL hWM
    ((tensorModule L.module M.module).presheaf.map p.op s)
  rw [← hs]
  let vW := N.module.presheaf.map p.op v
  change (L'.tensorAssociator M N).hom.app W
    ((tensorMap (tensorMap f (𝟙 M.module)) (𝟙 N.module)).app W
      (tensorSection (tensorModule L.module M.module) N.module W
        (tensorSection L.module M.module W sL sM) vW)) =
    (tensorMap f (𝟙 (tensorModule M.module N.module))).app W
      ((L.tensorAssociator M N).hom.app W
        (tensorSection (tensorModule L.module M.module) N.module W
          (tensorSection L.module M.module W sL sM) vW))
  rw [tensorMap_section, tensorMap_section]
  change (L'.tensorAssociator M N).hom.app W
    (tensorSection (tensorModule L'.module M.module) N.module W
      (tensorSection L'.module M.module W (f.app W sL) sM) vW) = _
  rw [tensorAssociator_app_tensorSection L' M N W x x x hWL' hWM hWN,
    tensorAssociator_app_tensorSection L M N W x x x hWL hWM hWN, tensorMap_section]
  rfl

#print axioms Line.tensorAssociator_naturality_left

end HodgeLean.Foundations.Curves.Picard.LineBundles
