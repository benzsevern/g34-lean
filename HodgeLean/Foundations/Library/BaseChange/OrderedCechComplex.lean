module

public import HodgeLean.Foundations.Library.BaseChange.DoubleCechSquares
public import Mathlib.Algebra.Homology.Embedding.ExtendHomology
public import Mathlib.Algebra.Homology.ShortComplex.ModuleCat

@[expose] public section

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open CategoryTheory
namespace AlgebraicGeometry.Scheme.Modules
universe u
variable {A : Type u} [CommRing A] {Y : Scheme.{u}}
    (g : Y ⟶ Spec (.of A)) (M : Y.Modules) (K : Y.OrderedAffineCover)

/-- The native ordered Čech complex, with its original restriction differential.
Source: Hartshorne, Algebraic Geometry, III.4, definition of Čech cohomology. -/
def orderedCechComplexNat : CochainComplex (ModuleCat.{u} A) ℕ :=
  CochainComplex.of (fun n => ModuleCat.of A ((toOModulePresheaf g M).cochain K n))
    (fun n => ModuleCat.ofHom ((toOModulePresheaf g M).d K n)) (by
      intro n
      apply ModuleCat.hom_ext
      exact (toOModulePresheaf g M).d_comp_d K n)

/-- Extend the original ordered Čech complex by zero in negative degrees.
Source: Hartshorne, Algebraic Geometry, III.4, definition of Čech cohomology. -/
def orderedCechComplex : CochainComplex (ModuleCat.{u} A) ℤ :=
  (orderedCechComplexNat g M K).extend ComplexShape.embeddingUpNat

/-- The extension retains the original module in every natural degree. -/
def orderedCechComplexXIso (n : ℕ) :
    (orderedCechComplex g M K).X (n : ℤ) ≅
      ModuleCat.of A ((toOModulePresheaf g M).cochain K n) :=
  (orderedCechComplexNat g M K).extendXIso ComplexShape.embeddingUpNat rfl

/-- The extended complex vanishes in negative degrees. -/
theorem orderedCechComplex_negative (n : ℤ) (hn : n < 0) :
    Limits.IsZero ((orderedCechComplex g M K).X n) := by
  apply HomologicalComplex.isZero_extend_X
  intro i
  change (i : ℤ) ≠ n
  omega

/-- Transporting the extended differential to natural degrees recovers the
original Čech differential, including its restriction maps. -/
theorem orderedCechComplex_d (n : ℕ) :
    (orderedCechComplex g M K).d (n : ℤ) ((n + 1 : ℕ) : ℤ) =
      (orderedCechComplexXIso g M K n).hom ≫
        ModuleCat.ofHom ((toOModulePresheaf g M).d K n) ≫
          (orderedCechComplexXIso g M K (n + 1)).inv := by
  simpa only [orderedCechComplex, orderedCechComplexXIso, orderedCechComplexNat,
    CochainComplex.of_d] using
    (HomologicalComplex.extend_d_eq (orderedCechComplexNat g M K)
      ComplexShape.embeddingUpNat (i' := (n : ℤ)) (j' := ((n + 1 : ℕ) : ℤ))
      (i := n) (j := n + 1) rfl rfl)

#print axioms orderedCechComplexNat
#print axioms orderedCechComplex
#print axioms orderedCechComplexXIso
#print axioms orderedCechComplex_negative
#print axioms orderedCechComplex_d
end AlgebraicGeometry.Scheme.Modules
