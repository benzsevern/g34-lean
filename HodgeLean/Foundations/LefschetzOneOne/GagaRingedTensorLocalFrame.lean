module

public import HodgeLean.Foundations.LefschetzOneOne.GagaRingedTensorFaithfulness

@[expose] public section

/-! # Actual local tensor frames for an arbitrary module factor -/
noncomputable section
set_option maxHeartbeats 200000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open CategoryTheory TopologicalSpace
namespace HodgeLean.Foundations.LefschetzOneOne.RingedTensor
universe u
variable {T : TopCat.{u}} {R : TopCat.Sheaf CommRingCat.{u} T}
variable {K P : SheafOfModules.{u} (scalarSheaf R)}

/-- A pair of actual neighbourhood isomorphisms trivializes the right tensor factor on that open. -/
def rightFactorIsoOfZigzag (M : SheafOfModules.{u} (scalarSheaf R))
    (a : K ⟶ P) (b : K ⟶ SheafOfModules.unit (scalarSheaf R)) (U : Opens T)
    [IsIso (a.over U)] [IsIso (b.over U)] : (tensor R M P).over U ≅ M.over U := by
  let F := SheafOfModules.overFunctor (scalarSheaf R) U
  haveI : IsIso ((map (𝟙 M) a).over U) := map_over_isIso (𝟙 M) a U
  haveI : IsIso ((map (𝟙 M) b).over U) := map_over_isIso (𝟙 M) b U
  exact (asIso (F.map (map (𝟙 M) a))).symm ≪≫
    asIso (F.map (map (𝟙 M) b)) ≪≫ F.mapIso (rightUnitIso M)

/-- The actual local right-factor isomorphism retains every original module arrow. -/
theorem rightFactorIsoOfZigzag_naturality {M N : SheafOfModules.{u} (scalarSheaf R)}
    (f : M ⟶ N) (a : K ⟶ P) (b : K ⟶ SheafOfModules.unit (scalarSheaf R)) (U : Opens T)
    [IsIso (a.over U)] [IsIso (b.over U)] :
    (map f (𝟙 P)).over U ≫ (rightFactorIsoOfZigzag N a b U).hom =
      (rightFactorIsoOfZigzag M a b U).hom ≫ f.over U := by
  let F := SheafOfModules.overFunctor (scalarSheaf R) U
  haveI : IsIso ((map (𝟙 M) a).over U) := map_over_isIso (𝟙 M) a U
  haveI : IsIso ((map (𝟙 N) a).over U) := map_over_isIso (𝟙 N) a U
  haveI : IsIso ((map (𝟙 M) b).over U) := map_over_isIso (𝟙 M) b U
  haveI : IsIso ((map (𝟙 N) b).over U) := map_over_isIso (𝟙 N) b U
  have ha : map (𝟙 M) a ≫ map f (𝟙 P) = map f (𝟙 K) ≫ map (𝟙 N) a := by
    rw [map_comp, map_comp, Category.id_comp, Category.comp_id, Category.id_comp, Category.comp_id]
  have hb : map (𝟙 M) b ≫ map f (𝟙 (SheafOfModules.unit _)) =
      map f (𝟙 K) ≫ map (𝟙 N) b := by
    rw [map_comp, map_comp, Category.id_comp, Category.comp_id, Category.id_comp, Category.comp_id]
  have haU := F.congr_map ha
  have hbU := F.congr_map hb
  have hfU := F.congr_map (rightUnitIso_naturality f)
  simp only [Functor.map_comp] at haU hbU hfU
  apply (cancel_epi (F.map (map (𝟙 M) a))).mp
  change F.map (map (𝟙 M) a) ≫ (F.map (map f (𝟙 P)) ≫
      inv (F.map (map (𝟙 N) a)) ≫ F.map (map (𝟙 N) b) ≫ F.map (rightUnitIso N).hom) =
    F.map (map (𝟙 M) a) ≫ (inv (F.map (map (𝟙 M) a)) ≫
      F.map (map (𝟙 M) b) ≫ F.map (rightUnitIso M).hom) ≫ F.map f
  simp only [Category.assoc, IsIso.hom_inv_id_assoc]
  rw [← Category.assoc, haU]
  simp only [Category.assoc, IsIso.hom_inv_id_assoc]
  rw [← hfU]
  simpa only [Category.assoc] using
    (congrArg (fun t ↦ t ≫ F.map (rightUnitIso N).hom) hbU).symm

/-- A specified local unit frame of the right factor gives an actual local tensor frame for every module. -/
def rightFactorFrameIso (M P : SheafOfModules.{u} (scalarSheaf R)) (U : Opens T)
    (e : P.over U ≅ SheafOfModules.unit ((scalarSheaf R).over U)) :
    (tensor R M P).over U ≅ M.over U := by
  let a := openSectionGeneratorMap P U (localFrameSection e)
  let eO : (SheafOfModules.unit (scalarSheaf R)).over U ≅
      SheafOfModules.unit ((scalarSheaf R).over U) := Iso.refl _
  let b := openSectionGeneratorMap (SheafOfModules.unit (scalarSheaf R)) U (localFrameSection eO)
  haveI : IsIso (a.over U) := frameGeneratorMap_over_isIso e
  haveI : IsIso (b.over U) := frameGeneratorMap_over_isIso eO
  exact rightFactorIsoOfZigzag M a b U

/-- The local tensor frame retains the originally specified module arrow. -/
theorem rightFactorFrameIso_naturality {M N P : SheafOfModules.{u} (scalarSheaf R)}
    (f : M ⟶ N) (U : Opens T)
    (e : P.over U ≅ SheafOfModules.unit ((scalarSheaf R).over U)) :
    (map f (𝟙 P)).over U ≫ (rightFactorFrameIso N P U e).hom =
      (rightFactorFrameIso M P U e).hom ≫ f.over U := by
  let a := openSectionGeneratorMap P U (localFrameSection e)
  let eO : (SheafOfModules.unit (scalarSheaf R)).over U ≅
      SheafOfModules.unit ((scalarSheaf R).over U) := Iso.refl _
  let b := openSectionGeneratorMap (SheafOfModules.unit (scalarSheaf R)) U (localFrameSection eO)
  haveI : IsIso (a.over U) := frameGeneratorMap_over_isIso e
  haveI : IsIso (b.over U) := frameGeneratorMap_over_isIso eO
  exact rightFactorIsoOfZigzag_naturality f a b U

#print axioms rightFactorFrameIso_naturality

#print axioms rightFactorIsoOfZigzag
#print axioms rightFactorFrameIso
#print axioms rightFactorIsoOfZigzag_naturality
end HodgeLean.Foundations.LefschetzOneOne.RingedTensor
