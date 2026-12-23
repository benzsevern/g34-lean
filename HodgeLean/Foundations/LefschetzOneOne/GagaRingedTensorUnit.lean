module

public import HodgeLean.Foundations.LefschetzOneOne.GagaRingedTensorPullback

@[expose] public section

/-! # Unit normalization of actual ringed-space tensor pullback -/
noncomputable section
set_option maxHeartbeats 200000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open CategoryTheory Opposite TopologicalSpace
namespace HodgeLean.Foundations.LefschetzOneOne.RingedTensor
universe u
variable {T S : TopCat.{u}} (f : T ⟶ S)
variable {A : TopCat.Sheaf CommRingCat.{u} S} {B : TopCat.Sheaf CommRingCat.{u} T}
variable [Functor.IsContinuous (Opens.map f) (Opens.grothendieckTopology S)
  (Opens.grothendieckTopology T)]
variable (φ : scalarSheaf A ⟶ ((Opens.map f).sheafPushforwardContinuous RingCat
  (Opens.grothendieckTopology S) (Opens.grothendieckTopology T)).obj (scalarSheaf B))

/-- Tensor multiplication preserves the specified structure-ring map under pushforward. -/
theorem pushforwardUnit_tensor :
    map (SheafOfModules.unitToPushforwardObjUnit φ) (SheafOfModules.unitToPushforwardObjUnit φ) ≫
      pushforwardTensorHom f φ (SheafOfModules.unit _) (SheafOfModules.unit _) ≫
      (SheafOfModules.pushforward φ).map (unitIso (SheafOfModules.unit (scalarSheaf B))).hom =
    (unitIso (SheafOfModules.unit (scalarSheaf A))).hom ≫ SheafOfModules.unitToPushforwardObjUnit φ := by
  apply hom_ext
  intro U s t
  change (unitIso (SheafOfModules.unit (scalarSheaf B))).hom.val.app (op ((Opens.map f).obj U))
    ((pushforwardTensorHom f φ _ _).val.app (op U)
      ((map (SheafOfModules.unitToPushforwardObjUnit φ)
        (SheafOfModules.unitToPushforwardObjUnit φ)).val.app (op U) (pure A _ _ U s t))) =
    (SheafOfModules.unitToPushforwardObjUnit φ).val.app (op U)
      ((unitIso (SheafOfModules.unit (scalarSheaf A))).hom.val.app (op U) (pure A _ _ U s t))
  rw [map_pure, pushforwardTensorHom_pure, unitIso_pure, unitIso_pure]
  exact ((φ.hom.app (op U)).hom.map_mul (show A.obj.obj (op U) from s)
    (show A.obj.obj (op U) from t)).symm

variable [(SheafOfModules.pushforward.{u} φ).IsRightAdjoint] [(Opens.map f).Final]
/-- The actual invertible unit comparison for the specified module pullback. -/
def pullbackUnit :
    (SheafOfModules.pullback φ).obj (SheafOfModules.unit (scalarSheaf A)) ≅
      SheafOfModules.unit (scalarSheaf B) := asIso (SheafOfModules.pullbackObjUnitToUnit φ)

/-- The actual unit comparison retains the specified structure-ring adjoint. -/
theorem pullbackUnit_adjunct :
    (SheafOfModules.pullbackPushforwardAdjunction φ).homEquiv _ _ (pullbackUnit f φ).hom =
      SheafOfModules.unitToPushforwardObjUnit φ :=
  SheafOfModules.pullbackPushforwardAdjunction_homEquiv_pullbackObjUnitToUnit φ

/-- The tensor pullback comparison has the specified unit normalization. -/
theorem pullbackTensorHom_unit :
    pullbackTensorHom f φ (SheafOfModules.unit _) (SheafOfModules.unit _) ≫
      map (pullbackUnit f φ).hom (pullbackUnit f φ).hom ≫
        (unitIso (SheafOfModules.unit (scalarSheaf B))).hom =
    (SheafOfModules.pullback φ).map (unitIso (SheafOfModules.unit (scalarSheaf A))).hom ≫
      (pullbackUnit f φ).hom := by
  let F := SheafOfModules.pullback φ
  let G := SheafOfModules.pushforward φ
  let D := SheafOfModules.pullbackPushforwardAdjunction φ
  let U := SheafOfModules.unit (scalarSheaf A)
  let V := SheafOfModules.unit (scalarSheaf B)
  let v := (pullbackUnit f φ).hom
  let w := SheafOfModules.unitToPushforwardObjUnit φ
  have hv : D.unit.app U ≫ G.map v = w :=
    SheafOfModules.pullbackPushforwardAdjunction_homEquiv_pullbackObjUnitToUnit φ
  apply (D.homEquiv _ _).injective
  rw [Adjunction.homEquiv_naturality_right, Adjunction.homEquiv_naturality_left,
    pullbackTensorHom_adjunct,
    pullbackUnit_adjunct, Functor.map_comp]
  change (map (D.unit.app U) (D.unit.app U) ≫ pushforwardTensorHom f φ (F.obj U) (F.obj U)) ≫
    (G.map (map v v) ≫ G.map (unitIso V).hom) = (unitIso U).hom ≫ w
  calc
    _ = (map (D.unit.app U) (D.unit.app U) ≫
        (pushforwardTensorHom f φ (F.obj U) (F.obj U) ≫ G.map (map v v))) ≫
        G.map (unitIso V).hom := by simp only [Category.assoc]
    _ = (map (D.unit.app U) (D.unit.app U) ≫
        (map (G.map v) (G.map v) ≫ pushforwardTensorHom f φ V V)) ≫
        G.map (unitIso V).hom := by rw [← pushforwardTensorHom_naturality]
    _ = map (D.unit.app U ≫ G.map v) (D.unit.app U ≫ G.map v) ≫
        pushforwardTensorHom f φ V V ≫ G.map (unitIso V).hom := by
      rw [← Category.assoc, map_comp]
      simp only [Category.assoc]
    _ = map w w ≫ pushforwardTensorHom f φ V V ≫ G.map (unitIso V).hom := by rw [hv]
    _ = (unitIso U).hom ≫ w := pushforwardUnit_tensor f φ

/-- The actual pullback tensor comparison is invertible on structure modules. -/
theorem pullbackTensorHom_unit_isIso :
    IsIso (pullbackTensorHom f φ (SheafOfModules.unit _) (SheafOfModules.unit _)) := by
  haveI : IsIso (map (pullbackUnit f φ).hom (pullbackUnit f φ).hom) :=
    inferInstanceAs (IsIso (iso (pullbackUnit f φ) (pullbackUnit f φ)).hom)
  haveI : IsIso ((pullbackTensorHom f φ (SheafOfModules.unit _) (SheafOfModules.unit _) ≫
      map (pullbackUnit f φ).hom (pullbackUnit f φ).hom) ≫
      (unitIso (SheafOfModules.unit (scalarSheaf B))).hom) := by
    rw [Category.assoc, pullbackTensorHom_unit]
    infer_instance
  haveI : IsIso (pullbackTensorHom f φ (SheafOfModules.unit _) (SheafOfModules.unit _) ≫
      map (pullbackUnit f φ).hom (pullbackUnit f φ).hom) :=
    IsIso.of_isIso_comp_right _ (unitIso (SheafOfModules.unit (scalarSheaf B))).hom
  exact IsIso.of_isIso_comp_right _ (map (pullbackUnit f φ).hom (pullbackUnit f φ).hom)

/-- Specified global unit frames make the actual tensor pullback comparison invertible. -/
theorem pullbackTensorHom_isIso_of_frames {M N : SheafOfModules.{u} (scalarSheaf A)}
    (e : M ≅ SheafOfModules.unit _) (g : N ≅ SheafOfModules.unit _) :
    IsIso (pullbackTensorHom f φ M N) := by
  let F := SheafOfModules.pullback φ
  haveI := pullbackTensorHom_unit_isIso f φ
  haveI : IsIso (map e.hom g.hom) := inferInstanceAs (IsIso (iso e g).hom)
  haveI : IsIso (map (F.map e.hom) (F.map g.hom)) :=
    inferInstanceAs (IsIso (iso (F.mapIso e) (F.mapIso g)).hom)
  haveI : IsIso (pullbackTensorHom f φ M N ≫ map (F.map e.hom) (F.map g.hom)) := by
    rw [← pullbackTensorHom_naturality]
    infer_instance
  exact IsIso.of_isIso_comp_right _ (map (F.map e.hom) (F.map g.hom))

#print axioms pushforwardUnit_tensor
#print axioms pullbackUnit
#print axioms pullbackUnit_adjunct
#print axioms pullbackTensorHom_unit
#print axioms pullbackTensorHom_unit_isIso
#print axioms pullbackTensorHom_isIso_of_frames
end HodgeLean.Foundations.LefschetzOneOne.RingedTensor
