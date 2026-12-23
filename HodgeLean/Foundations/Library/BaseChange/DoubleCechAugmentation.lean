module

public import HodgeLean.Foundations.Library.BaseChange.DoubleCechBicomplex

@[expose] public section

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open CategoryTheory
namespace AlgebraicGeometry.Scheme.Modules
universe u
variable {A : Type u} [CommRing A] {Y : Scheme.{u}}
    (g : Y ⟶ Spec (.of A)) (M : Y.Modules) (K L : Y.OrderedAffineCover)

/-- Restricting a genuine section gives a vertical degree-zero cocycle. -/
theorem doubleCech_augment_vertical (a : ℕ) :
    (doubleCechVertical g M K L a 0).comp (doubleCechAugment g M K L a) = 0 := by
  apply LinearMap.ext
  intro x
  funext s
  exact (toOpenH0 g M L (K.inter s) (x s)).property

/-- The original restriction augmentation, as a map from the concentrated column. -/
def doubleCechColumnAugmentationNat (a : ℕ) :
    (orderedCechRowBicomplexNat g M K).X a ⟶ doubleCechColumnNat g M K L a :=
  HomologicalComplex.mkHomFromSingle (ModuleCat.ofHom (doubleCechAugment g M K L a)) (by
    intro b hb
    have hb' : b = 1 := by simpa only [ComplexShape.up_Rel, zero_add] using hb.symm
    subst b
    simp only [doubleCechColumnNat, CochainComplex.of_d]
    apply ModuleCat.hom_ext
    exact doubleCech_augment_vertical g M K L a)

/-- The actual double Čech augmentation commutes with the horizontal differential.
Source: Hartshorne, Algebraic Geometry, III.4.5, double Čech comparison. -/
def doubleCechAugmentationNat :
    orderedCechRowBicomplexNat g M K ⟶ doubleCechBicomplexNat g M K L :=
  CochainComplex.ofHom (doubleCechColumnAugmentationNat g M K L) (by
    intro a
    apply HomologicalComplex.from_single_hom_ext
    simp only [HomologicalComplex.comp_f, doubleCechColumnAugmentationNat,
      HomologicalComplex.mkHomFromSingle_f, orderedCechRowBicomplexNat,
      Functor.mapHomologicalComplex_obj_d, HomologicalComplex.single_map_f_self,
      doubleCechBicomplexNat, CochainComplex.of_d, doubleCechColumnMapNat,
      orderedCechComplexNat]
    simp only [HomologicalComplex.singleObjXSelf, HomologicalComplex.singleObjXIsoOfEq,
      eqToIso_refl, Iso.refl_hom, Iso.refl_inv, Category.id_comp, Category.comp_id]
    apply ModuleCat.hom_ext
    exact doubleCech_augment_horizontal g M K L a)

/-- Extend the original augmentation by zero in both directions.
Source: Hartshorne, Algebraic Geometry, III.4.5, augmented double Čech complex. -/
def doubleCechAugmentation :
    orderedCechRowBicomplex g M K ⟶ doubleCechBicomplex g M K L :=
  HomologicalComplex.extendMap
    (((ComplexShape.embeddingUpNat.extendFunctor (ModuleCat.{u} A)).mapHomologicalComplex
      (ComplexShape.up ℕ)).map (doubleCechAugmentationNat g M K L))
    ComplexShape.embeddingUpNat

#print axioms doubleCech_augment_vertical
#print axioms doubleCechColumnAugmentationNat
#print axioms doubleCechAugmentationNat
#print axioms doubleCechAugmentation
end AlgebraicGeometry.Scheme.Modules
