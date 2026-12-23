module

public import HodgeLean.Foundations.Library.Families.AbelianDeformPolarisationFirstOrderFramesDefs

/-! # Equal classes from a Čech coboundary

Two degree-one cycles of the structure Čech complex of an ordered affine cover whose components
differ, on every ordered overlap `ij`, by `γ (ij 0) - γ (ij 1)` restricted from the charts, have the
same class. Used for the equality of classes of isomorphic modules with first-order frames
(Unit 8.6). -/

public section

noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open HodgeLean.Foundations.Library.Families.AbelianDeformCohomology (structureCech)
open Stacks.CategoryTheory.CechComplex (inter interπ)

namespace HodgeLean.Foundations.Library.Families.AbelianDeformPolarisationFirstOrderFramesCech

universe u

/-- Two degree-one cycles of the structure Čech complex whose components differ by
`γ (ij 0) - γ (ij 1)`, restricted to the overlaps, have the same class. -/
theorem homologyπ_eq_of_components_sub_eq {k : Type u} [Field k]
    (X : Over (Spec (CommRingCat.of k))) {K : X.left.OrderedAffineCover}
    (a b : (structureCech X K).cycles 1) (γ : ∀ i, Γ(X.left, K.U i))
    (h : ∀ ij : Fin 2 → K.ι,
      ((Stacks.CategoryTheory.CechComplex.π K.U (AbelianDeformCohomology.structureSections X)
          1 ij).hom (((structureCech X K).iCycles 1).hom a) : Γ(X.left, inter K.U ij)) -
        (Stacks.CategoryTheory.CechComplex.π K.U (AbelianDeformCohomology.structureSections X)
          1 ij).hom (((structureCech X K).iCycles 1).hom b) =
      (X.left.presheaf.map (homOfLE (leOfHom (interπ K.U ij 0))).op).hom (γ (ij 0)) -
        (X.left.presheaf.map (homOfLE (leOfHom (interπ K.U ij 1))).op).hom (γ (ij 1))) :
    ((structureCech X K).homologyπ 1).hom a = ((structureCech X K).homologyπ 1).hom b := by
  let F := AbelianDeformCohomology.structureSections X
  let g : ∀ x : Fin 1 → K.ι, ModuleCat.of k k ⟶ F.obj (Opposite.op (inter K.U x)) := fun x =>
    ModuleCat.ofHom (X := k) (Y := ↑(F.obj (Opposite.op (inter K.U x))))
      (LinearMap.toSpanSingleton k (↑(F.obj (Opposite.op (inter K.U x))))
      ((F.map (interπ K.U x 0).op).hom (-(γ (x 0)))))
  let c : (structureCech X K).X 0 := (Stacks.CategoryTheory.CechComplex.lift K.U F g).hom 1
  have hc : ∀ x : Fin 1 → K.ι, (Stacks.CategoryTheory.CechComplex.π K.U F 0 x).hom c =
      (F.map (interπ K.U x 0).op).hom (-(γ (x 0))) := fun x =>
    (ConcreteCategory.congr_hom (Stacks.CategoryTheory.CechComplex.lift_comp_π K.U F g x)
      (1 : k)).trans (LinearMap.toSpanSingleton_apply_one k
        (↑(F.obj (Opposite.op (inter K.U x)))) _)
  have hres : ∀ {U₁ U₂ U₃ : X.left.Opens} (f₁ : U₂ ⟶ U₁) (f₂ : U₃ ⟶ U₂) (h₃ : U₃ ≤ U₁)
      (s : Γ(X.left, U₁)),
      ((F.map f₂.op).hom ((F.map f₁.op).hom s) : Γ(X.left, U₃)) =
        (X.left.presheaf.map (homOfLE h₃).op).hom s := fun {U₁ U₂ U₃} f₁ f₂ h₃ s => by
    change (X.left.presheaf.map (homOfLE (leOfHom f₂)).op).hom
      ((X.left.presheaf.map (homOfLE (leOfHom f₁)).op).hom s) = _
    rw [← CommRingCat.comp_apply, ← Functor.map_comp]
    rfl
  have hd : ∀ y : Fin 2 → K.ι,
      ((Stacks.CategoryTheory.CechComplex.π K.U F 1 y).hom (((structureCech X K).d 0 1).hom c) :
        Γ(X.left, inter K.U y)) =
      (X.left.presheaf.map (homOfLE (leOfHom (interπ K.U y 0))).op).hom (γ (y 0)) -
        (X.left.presheaf.map (homOfLE (leOfHom (interπ K.U y 1))).op).hom (γ (y 1)) := by
    intro y
    have e1 : ((Stacks.CategoryTheory.CechComplex.π K.U F 1 y).hom
          (((structureCech X K).d 0 1).hom c) : Γ(X.left, inter K.U y)) =
        (F.map (Stacks.CategoryTheory.CechComplex.interMap K.U y fun _ ↦ 1).op).hom
            ((Stacks.CategoryTheory.CechComplex.π K.U F 0 (fun _ ↦ y 1)).hom c) -
          (F.map (Stacks.CategoryTheory.CechComplex.interMap K.U y fun _ ↦ 0).op).hom
            ((Stacks.CategoryTheory.CechComplex.π K.U F 0 (fun _ ↦ y 0)).hom c) :=
      ConcreteCategory.congr_hom (Stacks.CategoryTheory.CechComplex.d_zero_comp_π K.U F y) c
    rw [e1, hc, hc, hres _ _ (leOfHom (interπ K.U y 1)), hres _ _ (leOfHom (interπ K.U y 0)),
      map_neg, map_neg]
    exact neg_sub_neg _ _
  have hsub : ((structureCech X K).iCycles 1).hom a - ((structureCech X K).iCycles 1).hom b =
      ((structureCech X K).d 0 1).hom c := by
    have he : ModuleCat.ofHom (LinearMap.toSpanSingleton k _
          (((structureCech X K).iCycles 1).hom a - ((structureCech X K).iCycles 1).hom b)) =
        ModuleCat.ofHom (LinearMap.toSpanSingleton k _ (((structureCech X K).d 0 1).hom c)) := by
      apply Stacks.CategoryTheory.CechComplex.hom_ext K.U F
      intro s
      apply ModuleCat.hom_ext
      apply LinearMap.ext
      intro r
      change (Stacks.CategoryTheory.CechComplex.π K.U F 1 s).hom
          (r • (((structureCech X K).iCycles 1).hom a - ((structureCech X K).iCycles 1).hom b)) =
        (Stacks.CategoryTheory.CechComplex.π K.U F 1 s).hom (r • ((structureCech X K).d 0 1).hom c)
      rw [map_smul, map_smul, map_sub, hd s]
      exact congrArg (r • ·) (h s)
    exact (LinearMap.toSpanSingleton_apply_one k _ _).symm.trans
      ((ConcreteCategory.congr_hom he (1 : k)).trans (LinearMap.toSpanSingleton_apply_one k _ _))
  have hz : a - b = ((structureCech X K).toCycles 0 1).hom c := by
    apply (ModuleCat.mono_iff_injective ((structureCech X K).iCycles 1)).mp inferInstance
    have he : ((structureCech X K).iCycles 1).hom (((structureCech X K).toCycles 0 1).hom c) =
        ((structureCech X K).d 0 1).hom c :=
      ConcreteCategory.congr_hom ((structureCech X K).toCycles_i 0 1) c
    rw [map_sub, he, hsub]
  have hu : ((structureCech X K).homologyπ 1).hom (((structureCech X K).toCycles 0 1).hom c) = 0 :=
    ConcreteCategory.congr_hom ((structureCech X K).toCycles_comp_homologyπ (i := 0) (j := 1)) c
  rw [← sub_eq_zero, ← map_sub, hz, hu]

end HodgeLean.Foundations.Library.Families.AbelianDeformPolarisationFirstOrderFramesCech
