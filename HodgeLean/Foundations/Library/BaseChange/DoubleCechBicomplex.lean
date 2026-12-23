module

public import HodgeLean.Foundations.Library.BaseChange.OrderedCechComplex
public import Mathlib.Algebra.Homology.Additive
public import Mathlib.Algebra.Homology.Single
public import Mathlib.Algebra.Homology.TotalComplex

@[expose] public section

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open CategoryTheory
namespace AlgebraicGeometry.Scheme.Modules
universe u
variable {A : Type u} [CommRing A] {Y : Scheme.{u}}
    (g : Y ⟶ Spec (.of A)) (M : Y.Modules) (K L : Y.OrderedAffineCover)

/-- A column of the literal double Čech complex. -/
def doubleCechColumnNat (a : ℕ) : CochainComplex (ModuleCat.{u} A) ℕ :=
  CochainComplex.of (fun b => ModuleCat.of A (doubleCech g M K L a b))
    (fun b => ModuleCat.ofHom (doubleCechVertical g M K L a b)) (by
      intro b
      apply ModuleCat.hom_ext
      exact doubleCech_vertical_square g M K L a b)

/-- The original horizontal restriction differential is a column map. -/
def doubleCechColumnMapNat (a : ℕ) :
    doubleCechColumnNat g M K L a ⟶ doubleCechColumnNat g M K L (a + 1) :=
  CochainComplex.ofHom (fun b => ModuleCat.ofHom (doubleCechHorizontal g M K L a b)) (by
    intro b
    simp only [doubleCechColumnNat, CochainComplex.of_d]
    apply ModuleCat.hom_ext
    exact doubleCech_horizontal_vertical g M K L a b)

/-- The bicomplex of sections on the actual intersections of the two covers.
Source: Hartshorne, Algebraic Geometry, III.4.5, double Čech comparison. -/
def doubleCechBicomplexNat :
    HomologicalComplex₂ (ModuleCat.{u} A) (ComplexShape.up ℕ) (ComplexShape.up ℕ) :=
  CochainComplex.of (doubleCechColumnNat g M K L) (doubleCechColumnMapNat g M K L) (by
    intro a
    apply HomologicalComplex.Hom.ext
    funext b
    apply ModuleCat.hom_ext
    exact doubleCech_horizontal_square g M K L a b)

/-- Extend first the columns, then the horizontal complex, by zero.
Source: Hartshorne, Algebraic Geometry, III.4.5, first-quadrant double Čech complex. -/
def doubleCechBicomplex :
    HomologicalComplex₂ (ModuleCat.{u} A) (ComplexShape.up ℤ) (ComplexShape.up ℤ) :=
  (((ComplexShape.embeddingUpNat.extendFunctor (ModuleCat.{u} A)).mapHomologicalComplex
    (ComplexShape.up ℕ)).obj (doubleCechBicomplexNat g M K L)).extend
      ComplexShape.embeddingUpNat

/-- The native Čech complex concentrated in vertical degree zero. -/
def orderedCechRowBicomplexNat :
    HomologicalComplex₂ (ModuleCat.{u} A) (ComplexShape.up ℕ) (ComplexShape.up ℕ) :=
  ((HomologicalComplex.single (ModuleCat.{u} A) (ComplexShape.up ℕ) 0).mapHomologicalComplex
    (ComplexShape.up ℕ)).obj (orderedCechComplexNat g M K)

/-- Extend the concentrated native row by zero in both directions.
Source: Hartshorne, Algebraic Geometry, III.4.5, augmented double Čech complex. -/
def orderedCechRowBicomplex :
    HomologicalComplex₂ (ModuleCat.{u} A) (ComplexShape.up ℤ) (ComplexShape.up ℤ) :=
  (((ComplexShape.embeddingUpNat.extendFunctor (ModuleCat.{u} A)).mapHomologicalComplex
    (ComplexShape.up ℕ)).obj (orderedCechRowBicomplexNat g M K)).extend
      ComplexShape.embeddingUpNat

#print axioms doubleCechColumnNat
#print axioms doubleCechColumnMapNat
#print axioms doubleCechBicomplexNat
#print axioms doubleCechBicomplex
#print axioms orderedCechRowBicomplexNat
#print axioms orderedCechRowBicomplex
end AlgebraicGeometry.Scheme.Modules
