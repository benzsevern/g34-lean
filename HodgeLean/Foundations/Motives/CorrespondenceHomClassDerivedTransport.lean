module

public import HodgeLean.Foundations.Motives.CorrespondenceShiftedNormalization
public import HodgeLean.Foundations.Library.Topology.RationalSheafComparisonHomTransport

@[expose] public section

/-! # Derived transport of actual Hom-complex cohomology classes
-/
noncomputable section
open CategoryTheory CochainComplex CochainComplex.HomComplex Localization
open HodgeLean.Topology.RationalSheafComparison
namespace HodgeLean.Foundations.Motives
universe v w w'
set_option maxHeartbeats 200000
set_option maxRecDepth 4000

set_option backward.isDefEq.respectTransparency false in
/-- An exact functor transports the derived morphism represented by an actual Hom-complex cohomology class. -/
theorem functorClassTransport_derivedHom
    {C D : Type*} [Category.{v} C] [Category.{v} D] [Abelian C] [Abelian D]
    [HasDerivedCategory C] [HasDerivedCategory D]
    (F : C ⥤ D) [F.Additive] [Limits.PreservesFiniteLimits F] [Limits.PreservesFiniteColimits F]
    {K L : CochainComplex C ℤ} {K' L' : CochainComplex D ℤ}
    [HasSmallLocalizedShiftedHom.{w} (HomologicalComplex.quasiIso C (.up ℤ)) ℤ K L]
    [HasSmallLocalizedShiftedHom.{w'} (HomologicalComplex.quasiIso D (.up ℤ)) ℤ K' L']
    (a : K' ⟶ (F.mapHomologicalComplex (.up ℤ)).obj K)
    (c : (F.mapHomologicalComplex (.up ℤ)).obj L ⟶ L')
    (n : ℤ) (x : CohomologyClass K L n) :
    SmallShiftedHom.equiv (HomologicalComplex.quasiIso D (.up ℤ)) DerivedCategory.Q
        (functorClassTransport F a c n x).toSmallShiftedHom.{w'} =
      DerivedCategory.Q.map a ≫ F.mapDerivedCategoryFactors.inv.app K ≫
        (SmallShiftedHom.equiv (HomologicalComplex.quasiIso C (.up ℤ)) DerivedCategory.Q
          x.toSmallShiftedHom.{w}).map F.mapDerivedCategory ≫
        (F.mapDerivedCategoryFactors.hom.app L ≫ DerivedCategory.Q.map c)⟦n⟧' := by
  obtain ⟨z, rfl⟩ := x.mk_surjective
  rw [functorClassTransport_mk]
  simp only [CohomologyClass.equiv_toSmallShiftedHom_mk,
    Cocycle.equivHomShift_symm_postcomp, Cocycle.equivHomShift_symm_precomp]
  simp only [Category.assoc]
  rw [shiftedHom_map_normalization, functorCocycle_derivedHom]
  simp only [ShiftedHom.mk₀_comp, ShiftedHom.comp_mk₀, Functor.map_comp, Category.assoc]

end HodgeLean.Foundations.Motives
