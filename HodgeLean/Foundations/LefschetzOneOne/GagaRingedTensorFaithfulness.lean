module

public import HodgeLean.Foundations.LefschetzOneOne.GagaRingedTensorRightUnit
public import HodgeLean.Foundations.LefschetzOneOne.GagaRingedTensorLocalIso
public import HodgeLean.Foundations.LefschetzOneOne.GagaRingedLocalExt
public import HodgeLean.Foundations.LefschetzOneOne.GagaFrameGenerator

@[expose] public section

/-! # Faithfulness of tensoring with an actual locally rank-one factor -/
noncomputable section
set_option maxHeartbeats 200000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open CategoryTheory Opposite TopologicalSpace
namespace HodgeLean.Foundations.LefschetzOneOne.RingedTensor
universe u
variable {T : TopCat.{u}} {R : TopCat.Sheaf CommRingCat.{u} T}
variable {M N P Q : SheafOfModules.{u} (scalarSheaf R)}

/-- A local isomorphism of right factors transports equality of actual tensor arrows. -/
theorem map_right_eq_iff_of_over (f g : M ⟶ N) (p : P ⟶ Q) (U : Opens T)
    [IsIso (p.over U)] :
    (map f (𝟙 P)).over U = (map g (𝟙 P)).over U ↔
      (map f (𝟙 Q)).over U = (map g (𝟙 Q)).over U := by
  let F := SheafOfModules.overFunctor (scalarSheaf R) U
  haveI : IsIso ((map (𝟙 M) p).over U) := map_over_isIso (𝟙 M) p U
  haveI : IsIso ((map (𝟙 N) p).over U) := map_over_isIso (𝟙 N) p U
  have hf : map (𝟙 M) p ≫ map f (𝟙 Q) = map f (𝟙 P) ≫ map (𝟙 N) p := by
    rw [map_comp, map_comp, Category.id_comp, Category.comp_id, Category.id_comp, Category.comp_id]
  have hg : map (𝟙 M) p ≫ map g (𝟙 Q) = map g (𝟙 P) ≫ map (𝟙 N) p := by
    rw [map_comp, map_comp, Category.id_comp, Category.comp_id, Category.id_comp, Category.comp_id]
  have hfU : F.map (map (𝟙 M) p) ≫ F.map (map f (𝟙 Q)) =
      F.map (map f (𝟙 P)) ≫ F.map (map (𝟙 N) p) := by
    rw [← Functor.map_comp, ← Functor.map_comp, hf]
  have hgU : F.map (map (𝟙 M) p) ≫ F.map (map g (𝟙 Q)) =
      F.map (map g (𝟙 P)) ≫ F.map (map (𝟙 N) p) := by
    rw [← Functor.map_comp, ← Functor.map_comp, hg]
  constructor
  · intro h
    change F.map (map f (𝟙 P)) = F.map (map g (𝟙 P)) at h
    apply (cancel_epi (F.map (map (𝟙 M) p))).mp
    rw [hfU, hgU, h]
  · intro h
    change F.map (map f (𝟙 Q)) = F.map (map g (𝟙 Q)) at h
    apply (cancel_mono (F.map (map (𝟙 N) p))).mp
    rw [← hfU, ← hgU, h]

/-- Actual right-unit tensor equality detects the original arrows on each open subsite. -/
theorem map_right_unit_over_injective (f g : M ⟶ N) (U : Opens T)
    (h : (map f (𝟙 (SheafOfModules.unit _))).over U =
      (map g (𝟙 (SheafOfModules.unit _))).over U) : f.over U = g.over U := by
  let F := SheafOfModules.overFunctor (scalarSheaf R) U
  apply (cancel_epi (F.map (rightUnitIso M).hom)).mp
  have hf := F.congr_map (rightUnitIso_naturality f)
  have hg := F.congr_map (rightUnitIso_naturality g)
  simp only [Functor.map_comp] at hf hg
  change F.map (rightUnitIso M).hom ≫ F.map f = F.map (rightUnitIso M).hom ≫ F.map g
  change F.map (map f (𝟙 (SheafOfModules.unit _))) =
    F.map (map g (𝟙 (SheafOfModules.unit _))) at h
  rw [← hf, ← hg, h]

/-- Tensoring by a module with actual local unit frames detects equality of all actual arrows. -/
theorem map_right_injective_of_localFrames (P : SheafOfModules.{u} (scalarSheaf R))
    (hP : ∀ x : T, ∃ U : Opens T, x ∈ U ∧
      Nonempty (P.over U ≅ SheafOfModules.unit ((scalarSheaf R).over U))) :
    Function.Injective (fun f : M ⟶ N ↦ map f (𝟙 P)) := by
  intro f g h
  apply sheafModule_hom_ext_over f g
  intro x
  obtain ⟨U, hx, ⟨e⟩⟩ := hP x
  let a := openSectionGeneratorMap P U (localFrameSection e)
  let eO : (SheafOfModules.unit (scalarSheaf R)).over U ≅
      SheafOfModules.unit ((scalarSheaf R).over U) := Iso.refl _
  let b := openSectionGeneratorMap (SheafOfModules.unit (scalarSheaf R)) U (localFrameSection eO)
  haveI : IsIso (a.over U) := frameGeneratorMap_over_isIso e
  haveI : IsIso (b.over U) := frameGeneratorMap_over_isIso eO
  have hU : (map f (𝟙 P)).over U = (map g (𝟙 P)).over U :=
    congrArg (fun q ↦ q.over U) h
  have hK := (map_right_eq_iff_of_over f g a U).mpr hU
  have hO := (map_right_eq_iff_of_over f g b U).mp hK
  exact ⟨U, hx, map_right_unit_over_injective f g U hO⟩

#print axioms map_right_eq_iff_of_over
#print axioms map_right_unit_over_injective
#print axioms map_right_injective_of_localFrames
end HodgeLean.Foundations.LefschetzOneOne.RingedTensor
