module

public import HodgeLean.Foundations.Library.BaseChange.OrderedCechComplex
public import Mathlib.Algebra.Category.ModuleCat.Abelian

@[expose] public section

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open CategoryTheory
namespace HodgeLean.Foundations.Library.BaseChange
universe u

/-- The concrete homology quotient of a short complex is its categorical homology.
Source: Hartshorne, Algebraic Geometry, III.1, cohomology of complexes. -/
def nativeShortComplexHomologyEquiv {A : Type u} [CommRing A]
    (S : ShortComplex (ModuleCat.{u} A)) :
    (LinearMap.ker S.g.hom ⧸
      (LinearMap.range S.f.hom).comap (LinearMap.ker S.g.hom).subtype) ≃ₗ[A]
        S.homology := by
  have hr : S.moduleCatToCycles.range =
      (LinearMap.range S.f.hom).comap (LinearMap.ker S.g.hom).subtype := by
    ext x
    constructor
    · rintro ⟨y, hy⟩
      exact ⟨y, congrArg Subtype.val hy⟩
    · rintro ⟨y, hy⟩
      exact ⟨y, Subtype.ext hy⟩
  exact (Submodule.quotEquivOfEq _ _ hr).symm.trans
    S.moduleCatHomologyIso.symm.toLinearEquiv

#print axioms nativeShortComplexHomologyEquiv
end HodgeLean.Foundations.Library.BaseChange

namespace AlgebraicGeometry.Scheme.Modules
universe u
variable {A : Type u} [CommRing A] {Y : Scheme.{u}}
    (g : Y ⟶ Spec (.of A)) (M : Y.Modules) (K : Y.OrderedAffineCover)

/-- Native positive Čech cohomology is the homology of its original complex.
Source: Hartshorne, Algebraic Geometry, III.4, definition of Čech cohomology. -/
def orderedCechComplexNatHSuccEquiv (q : ℕ) :
    (toOModulePresheaf g M).HSucc K q ≃ₗ[A]
      (orderedCechComplexNat g M K).homology (q + 1) := by
  let C := orderedCechComplexNat g M K
  let S : ShortComplex (ModuleCat.{u} A) := ShortComplex.mk
    (ModuleCat.ofHom ((toOModulePresheaf g M).d K q))
    (ModuleCat.ofHom ((toOModulePresheaf g M).d K (q + 1))) (by
      apply ModuleCat.hom_ext
      exact (toOModulePresheaf g M).d_comp_d K q)
  let i : C.sc' q (q + 1) (q + 1 + 1) ≅ S :=
    ShortComplex.isoMk (Iso.refl _) (Iso.refl _) (Iso.refl _)
      (by simpa only [Iso.refl_hom, Category.id_comp, Category.comp_id, S, C,
        orderedCechComplexNat, HomologicalComplex.sc',
        HomologicalComplex.shortComplexFunctor'_obj_g,
        HomologicalComplex.shortComplexFunctor'_obj_f] using
        (CochainComplex.of_d (fun n => ModuleCat.of A ((toOModulePresheaf g M).cochain K n))
          (fun n => ModuleCat.ofHom ((toOModulePresheaf g M).d K n)) q).symm)
      (by simpa only [Iso.refl_hom, Category.id_comp, Category.comp_id, S, C,
        orderedCechComplexNat, HomologicalComplex.sc',
        HomologicalComplex.shortComplexFunctor'_obj_g,
        HomologicalComplex.shortComplexFunctor'_obj_f] using
        (CochainComplex.of_d (fun n => ModuleCat.of A ((toOModulePresheaf g M).cochain K n))
          (fun n => ModuleCat.ofHom ((toOModulePresheaf g M).d K n)) (q + 1)).symm)
  let e' : (toOModulePresheaf g M).HSucc K q ≃ₗ[A]
      (C.sc' q (q + 1) (q + 1 + 1)).homology :=
    (HodgeLean.Foundations.Library.BaseChange.nativeShortComplexHomologyEquiv S).trans
      (ShortComplex.homologyMapIso i).symm.toLinearEquiv
  exact e'.trans (C.homologyIsoSc' q (q + 1) (q + 1 + 1)
    (by simp) (by simp)).symm.toLinearEquiv

/-- Extension by zero identifies native positive Čech cohomology with
homology of the integer-indexed original complex.
Source: Hartshorne, Algebraic Geometry, III.4, definition of Čech cohomology. -/
def orderedCechComplexHSuccEquiv (q : ℕ) :
    (toOModulePresheaf g M).HSucc K q ≃ₗ[A]
      (orderedCechComplex g M K).homology ((q : ℤ) + 1) :=
  (orderedCechComplexNatHSuccEquiv g M K q).trans
    ((orderedCechComplexNat g M K).extendHomologyIso ComplexShape.embeddingUpNat
      (j := q + 1) (j' := (q : ℤ) + 1) (by simp)).symm.toLinearEquiv

#print axioms orderedCechComplexNatHSuccEquiv
#print axioms orderedCechComplexHSuccEquiv
end AlgebraicGeometry.Scheme.Modules
