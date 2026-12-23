module

import HodgeLean.Foundations.Library.Families.AbelianDeformGeneratorUnit7Defs

/-! Tensor and homology identities for the degree-one Čech transport. -/

open CategoryTheory
open scoped TensorProduct

namespace HodgeLean.Foundations.Library.Families.AbelianDeformGenerator

open HomologicalComplex (homologyMap homologyMap_comp)

universe u

/-- Transport the coherent and coefficient factors before reassociating the tensor product. -/
private noncomputable def transportCoordinates
    {k H H' V I T : Type u} [Field k] [AddCommGroup H] [AddCommGroup H'] [AddCommGroup V]
    [AddCommGroup I] [AddCommGroup T] [Module k H] [Module k H'] [Module k V] [Module k I]
    [Module k T] (a : H ≃ₗ[k] H') (e : (V ⊗[k] I) ≃ₗ[k] T) :
    (H ⊗[k] T) ≃ₗ[k] ((H' ⊗[k] V) ⊗[k] I) :=
  (TensorProduct.congr a e.symm).trans (TensorProduct.assoc k H' V I).symm

private theorem transportCoordinates_natural
    {k H J W W' V I T : Type u} [Field k] [AddCommGroup H] [AddCommGroup J] [AddCommGroup W]
    [AddCommGroup W'] [AddCommGroup V] [AddCommGroup I] [AddCommGroup T] [Module k H] [Module k J]
    [Module k W] [Module k W'] [Module k V] [Module k I] [Module k T]
    (a : H ≃ₗ[k] W) (b : J ≃ₗ[k] W') (e : (V ⊗[k] I) ≃ₗ[k] T)
    (f : H →ₗ[k] J) (g : W →ₗ[k] W') (d : T →ₗ[k] T) (l : V →ₗ[k] V)
    (hf : ∀ x, b (f x) = g (a x))
    (hd : ∀ y, e.symm (d y) = (l.rTensor I) (e.symm y)) (z : H ⊗[k] T) :
    transportCoordinates b e (TensorProduct.map f d z) =
      TensorProduct.map (TensorProduct.map g l) LinearMap.id (transportCoordinates a e z) := by
  change (TensorProduct.assoc k W' V I).symm
      (TensorProduct.map b.toLinearMap e.symm.toLinearMap (TensorProduct.map f d z)) =
    TensorProduct.map (TensorProduct.map g l) LinearMap.id
      ((TensorProduct.assoc k W V I).symm (TensorProduct.map a.toLinearMap e.symm.toLinearMap z))
  rw [TensorProduct.map_map, TensorProduct.map_map_assoc_symm, TensorProduct.map_map]
  rw [show b.toLinearMap.comp f = g.comp a.toLinearMap from LinearMap.ext hf,
    show e.symm.toLinearMap.comp d = (l.rTensor I).comp e.symm.toLinearMap from LinearMap.ext hd]
  rfl

/-- With both homology identifications fixed, the two cochain squares determine
the coherent and Lie actions in the same coordinates. -/
private theorem transportCoordinates_faces
    {k S W V I : Type u} [Field k] [CommRing S] [AddCommGroup W] [Module k W]
    [AddCommGroup V] [Module k V] [AddCommGroup I] [Module k I]
    {T : ModuleCat.{u} k} {A B : CochainComplex (ModuleCat.{u} k) ℕ}
    {C M : CochainComplex (ModuleCat.{u} S) ℕ}
    (Z : CochainComplex (ModuleCat.{u} k) ℕ ⥤ CochainComplex (ModuleCat.{u} S) ℕ)
    (q : C ≅ Z.obj A) (r : M ≅ Z.obj B)
    (α : (Z.obj A).homology 1 ≃+ (A.homology 1 ⊗[k] T))
    (β : (Z.obj B).homology 1 ≃+ (B.homology 1 ⊗[k] T))
    (a : A.homology 1 ≃ₗ[k] W) (b : B.homology 1 ≃ₗ[k] W)
    (e : (V ⊗[k] I) ≃ₗ[k] T) (g : W →ₗ[k] W) (l : V →ₗ[k] V)
    (source target : C ⟶ M) (ref pb : A ⟶ B) (D : T ⟶ T) (τ : Z.obj B ⟶ Z.obj B)
    (hs : source ≫ r.hom = q.hom ≫ Z.map ref ≫ τ)
    (ht : target ≫ r.hom = q.hom ≫ Z.map pb)
    (hmap : ∀ (f : A ⟶ B) (y : (Z.obj A).homology 1),
      β ((homologyMap (Z.map f) 1).hom y) = (homologyMap f 1).hom.rTensor T (α y))
    (hcoeff : ∀ y, β ((homologyMap τ 1).hom y) = D.hom.lTensor _ (β y))
    (href : ∀ w, b ((homologyMap ref 1).hom w) = a w)
    (hpb : ∀ w, b ((homologyMap pb 1).hom w) = g (a w))
    (hD : ∀ w, e.symm (D.hom w) = l.rTensor I (e.symm w)) (x : C.homology 1) :
    transportCoordinates b e (β ((homologyMap r.hom 1).hom ((homologyMap target 1).hom x))) =
      TensorProduct.map (TensorProduct.map g LinearMap.id) LinearMap.id
        (transportCoordinates a e (α ((homologyMap q.hom 1).hom x))) ∧
    transportCoordinates b e (β ((homologyMap r.hom 1).hom ((homologyMap source 1).hom x))) =
      TensorProduct.map (TensorProduct.map LinearMap.id l) LinearMap.id
        (transportCoordinates a e (α ((homologyMap q.hom 1).hom x))) := by
  let y := (homologyMap q.hom 1).hom x
  constructor
  · have h := congrArg (fun f : C ⟶ Z.obj B => (homologyMap f 1).hom x) ht
    simp only [homologyMap_comp, ModuleCat.hom_comp, LinearMap.comp_apply] at h
    rw [h, hmap]
    exact transportCoordinates_natural a b e (homologyMap pb 1).hom g LinearMap.id LinearMap.id
      hpb (fun t => (LinearMap.rTensor_id_apply I V (e.symm t)).symm) (α y)
  · have h := congrArg (fun f : C ⟶ Z.obj B => (homologyMap f 1).hom x) hs
    simp only [homologyMap_comp, ModuleCat.hom_comp, LinearMap.comp_apply] at h
    rw [h, hcoeff, hmap]
    change transportCoordinates b e (TensorProduct.map LinearMap.id D.hom
      (TensorProduct.map (homologyMap ref 1).hom LinearMap.id (α y))) = _
    rw [TensorProduct.map_map, LinearMap.id_comp, LinearMap.comp_id]
    exact transportCoordinates_natural a b e (homologyMap ref 1).hom LinearMap.id D.hom l
      href hD (α y)

end HodgeLean.Foundations.Library.Families.AbelianDeformGenerator
