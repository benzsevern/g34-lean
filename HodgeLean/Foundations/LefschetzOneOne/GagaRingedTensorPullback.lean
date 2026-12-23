module

public import HodgeLean.Foundations.LefschetzOneOne.GagaRingedTensorSections

@[expose] public section

/-! # Actual tensor comparison for ringed-space module pullback -/
noncomputable section
set_option maxHeartbeats 200000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open CategoryTheory Opposite TopologicalSpace
open scoped TensorProduct
namespace HodgeLean.Foundations.LefschetzOneOne.RingedTensor
universe u
variable {T S : TopCat.{u}} (f : T ⟶ S)
variable {A : TopCat.Sheaf CommRingCat.{u} S} {B : TopCat.Sheaf CommRingCat.{u} T}
variable [Functor.IsContinuous (Opens.map f) (Opens.grothendieckTopology S)
  (Opens.grothendieckTopology T)]
variable (φ : scalarSheaf A ⟶ ((Opens.map f).sheafPushforwardContinuous RingCat
  (Opens.grothendieckTopology S) (Opens.grothendieckTopology T)).obj (scalarSheaf B))

/-- Sectionwise tensor multiplication under the specified ringed-space pushforward. -/
def pushforwardTensorPresheaf (M N : SheafOfModules.{u} (scalarSheaf B)) :
    PresheafOfModulesOfCommRing.Monoidal.tensorObj (R := A.obj)
      ((SheafOfModules.pushforward φ).obj M).val ((SheafOfModules.pushforward φ).obj N).val ⟶
      ((SheafOfModules.pushforward φ).obj (tensor B M N)).val := by
  refine PresheafOfModulesOfCommRing.homMk (fun U ↦ ?_) ?_
  · refine ModuleCat.MonoidalCategory.tensorLift
      (fun s t ↦ pure B M N ((Opens.map f).obj U.unop) s t) ?_ ?_ ?_ ?_
    · intro s s' t
      exact pure_add_left B M N _ s s' t
    · intro a s t
      let c : B.obj.obj (op ((Opens.map f).obj U.unop)) := φ.hom.app U a
      change pure B M N _ (c • (show M.val.obj (op ((Opens.map f).obj U.unop)) from s)) t =
        c • pure B M N _ s t
      exact pure_smul_left B M N _ _ s t
    · intro s t t'
      exact pure_add_right B M N _ s t t'
    · intro a s t
      let c : B.obj.obj (op ((Opens.map f).obj U.unop)) := φ.hom.app U a
      change pure B M N _ s (c • (show N.val.obj (op ((Opens.map f).obj U.unop)) from t)) =
        c • pure B M N _ s t
      exact pure_smul_right B M N _ _ s t
  · intro U V g
    apply ModuleCat.MonoidalCategory.tensor_ext
    intro s t
    exact (pure_restrict B M N ((Opens.map f).map g.unop).le s t).symm

/-- The actual tensor comparison under the specified module pushforward. -/
def pushforwardTensorHom (M N : SheafOfModules.{u} (scalarSheaf B)) :
    tensor A ((SheafOfModules.pushforward φ).obj M) ((SheafOfModules.pushforward φ).obj N) ⟶
      (SheafOfModules.pushforward φ).obj (tensor B M N) :=
  (PresheafOfModules.sheafificationHomEquiv (𝟙 (scalarSheaf A).obj)).symm
    (pushforwardTensorPresheaf f φ M N)

/-- The comparison sends an actual pure section to the prescribed pure section on its inverse-image open. -/
theorem pushforwardTensorHom_pure (M N : SheafOfModules.{u} (scalarSheaf B))
    (U : Opens S) (s : ((SheafOfModules.pushforward φ).obj M).val.obj (op U))
    (t : ((SheafOfModules.pushforward φ).obj N).val.obj (op U)) :
    (pushforwardTensorHom f φ M N).val.app (op U)
      (pure A ((SheafOfModules.pushforward φ).obj M) ((SheafOfModules.pushforward φ).obj N) U s t) =
        pure B M N ((Opens.map f).obj U) s t := by
  have he := (PresheafOfModules.sheafificationHomEquiv
    (F := (SheafOfModules.pushforward φ).obj (tensor B M N))
    (𝟙 (scalarSheaf A).obj)).apply_symm_apply (pushforwardTensorPresheaf f φ M N)
  exact congrArg (fun h ↦ h.app (op U) (s ⊗ₜ[A.obj.obj (op U)] t)) he

/-- The actual tensor pushforward comparison is natural in both module arguments. -/
theorem pushforwardTensorHom_naturality {M M' N N' : SheafOfModules.{u} (scalarSheaf B)}
    (a : M ⟶ M') (b : N ⟶ N') :
    map ((SheafOfModules.pushforward φ).map a) ((SheafOfModules.pushforward φ).map b) ≫
        pushforwardTensorHom f φ M' N' =
      pushforwardTensorHom f φ M N ≫ (SheafOfModules.pushforward φ).map (map a b) := by
  apply hom_ext
  intro U s t
  change (pushforwardTensorHom f φ M' N').val.app (op U)
    ((map ((SheafOfModules.pushforward φ).map a) ((SheafOfModules.pushforward φ).map b)).val.app
      (op U) (pure A _ _ U s t)) =
    (map a b).val.app (op ((Opens.map f).obj U))
      ((pushforwardTensorHom f φ M N).val.app (op U) (pure A _ _ U s t))
  rw [map_pure, pushforwardTensorHom_pure, pushforwardTensorHom_pure]
  exact (map_pure a b ((Opens.map f).obj U) s t).symm

variable [(SheafOfModules.pushforward.{u} φ).IsRightAdjoint]
/-- The actual module pullback tensor comparison is the mate of pushforward tensor multiplication. -/
def pullbackTensorHom (M N : SheafOfModules.{u} (scalarSheaf A)) :
    (SheafOfModules.pullback φ).obj (tensor A M N) ⟶
      tensor B ((SheafOfModules.pullback φ).obj M) ((SheafOfModules.pullback φ).obj N) :=
  ((SheafOfModules.pullbackPushforwardAdjunction φ).homEquiv _ _).symm
    (map ((SheafOfModules.pullbackPushforwardAdjunction φ).unit.app M)
      ((SheafOfModules.pullbackPushforwardAdjunction φ).unit.app N) ≫
      pushforwardTensorHom f φ ((SheafOfModules.pullback φ).obj M)
        ((SheafOfModules.pullback φ).obj N))

/-- The pullback tensor comparison has its originally specified adjoint. -/
theorem pullbackTensorHom_adjunct (M N : SheafOfModules.{u} (scalarSheaf A)) :
    (SheafOfModules.pullbackPushforwardAdjunction φ).homEquiv _ _ (pullbackTensorHom f φ M N) =
      map ((SheafOfModules.pullbackPushforwardAdjunction φ).unit.app M)
        ((SheafOfModules.pullbackPushforwardAdjunction φ).unit.app N) ≫
      pushforwardTensorHom f φ ((SheafOfModules.pullback φ).obj M)
        ((SheafOfModules.pullback φ).obj N) := Equiv.apply_symm_apply _ _

/-- The actual pullback tensor comparison is natural in both module arguments. -/
theorem pullbackTensorHom_naturality {M M' N N' : SheafOfModules.{u} (scalarSheaf A)}
    (a : M ⟶ M') (b : N ⟶ N') :
    (SheafOfModules.pullback φ).map (map a b) ≫ pullbackTensorHom f φ M' N' =
      pullbackTensorHom f φ M N ≫
        map ((SheafOfModules.pullback φ).map a) ((SheafOfModules.pullback φ).map b) := by
  let D := SheafOfModules.pullbackPushforwardAdjunction φ
  have ha : a ≫ D.unit.app M' = D.unit.app M ≫
      (SheafOfModules.pushforward φ).map ((SheafOfModules.pullback φ).map a) := D.unit.naturality a
  have hb : b ≫ D.unit.app N' = D.unit.app N ≫
      (SheafOfModules.pushforward φ).map ((SheafOfModules.pullback φ).map b) := D.unit.naturality b
  apply (D.homEquiv _ _).injective
  rw [Adjunction.homEquiv_naturality_left, Adjunction.homEquiv_naturality_right]
  rw [pullbackTensorHom_adjunct, pullbackTensorHom_adjunct]
  change map a b ≫ (map (D.unit.app M') (D.unit.app N') ≫ _) =
    (map (D.unit.app M) (D.unit.app N) ≫ _) ≫ _
  rw [← Category.assoc, map_comp, ha, hb, ← map_comp]
  rw [Category.assoc, pushforwardTensorHom_naturality]
  simp only [Category.assoc]

#print axioms pushforwardTensorPresheaf
#print axioms pushforwardTensorHom
#print axioms pushforwardTensorHom_pure
#print axioms pushforwardTensorHom_naturality
#print axioms pullbackTensorHom
#print axioms pullbackTensorHom_adjunct
#print axioms pullbackTensorHom_naturality
end HodgeLean.Foundations.LefschetzOneOne.RingedTensor
