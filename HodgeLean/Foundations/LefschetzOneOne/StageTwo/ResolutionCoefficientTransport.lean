module

public import HodgeLean.Foundations.Library.Topology.RationalSheafComparisonExtHomology
public import HodgeLean.Foundations.LefschetzOneOne.StageTwo.ResolutionCoefficientClasses
public import HodgeLean.Foundations.LefschetzOneOne.StageTwo.IntegralResolutionCohomology

@[expose] public section

/-! Coefficient transport through the integer-generator Hom-complex identification. -/
noncomputable section
set_option maxHeartbeats 200000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open CategoryTheory CategoryTheory.Limits CochainComplex CochainComplex.HomComplex
open HodgeLean.Topology.RationalSheafComparison
namespace HodgeLean.Foundations.LefschetzOneOne.StageTwo.IntegralSingular

/-- The integer-generator Hom-complex identification respects postcomposition. -/
theorem integerHomComplexIso_id_transport (X : TopCat.{0})
    (K L : CochainComplex (TopCat.Sheaf AddCommGrpCat X) ℤ)
    (c : ((𝟭 (TopCat.Sheaf AddCommGrpCat X)).mapHomologicalComplex (.up ℤ)).obj K ⟶ L) :
    functorHomTransport (𝟭 (TopCat.Sheaf AddCommGrpCat X))
      ((CochainComplex.singleFunctor _ 0).map
          (𝟙 ((TopCat.Sheaf.constantFunctor X).obj (AddCommGrpCat.of (ULift ℤ)))) ≫
        ((𝟭 (TopCat.Sheaf AddCommGrpCat X)).mapCochainComplexSingleFunctor 0).inv.app
          ((TopCat.Sheaf.constantFunctor X).obj (AddCommGrpCat.of (ULift ℤ)))) c ≫
      (integerHomComplexIso X L).hom =
    (integerHomComplexIso X K).hom ≫
      ((TopCat.Sheaf.IsFlasque.BoundedBelowComplex.globalSectionsFunctor X
        ).mapHomologicalComplex (.up ℤ)).map c := by
  apply HomologicalComplex.Hom.ext
  funext n
  ext z
  obtain ⟨g, rfl⟩ := Cochain.fromSingleMk_surjective z n (zero_add n)
  change (integerHomIso X).hom.app (L.X n)
    (Cochain.fromSingleEquiv (zero_add n)
      (functorCochainTransport (𝟭 (TopCat.Sheaf AddCommGrpCat X)) _ c
        (Cochain.fromSingleMk g (zero_add n)))) = _
  erw [fromSingleEquiv_functorTransport (𝟭 (TopCat.Sheaf AddCommGrpCat X)) c (𝟙 _) g]
  simp only [Functor.id_map, Category.id_comp]
  have hn := ConcreteCategory.congr_hom ((integerHomIso X).hom.naturality (c.f n)) g
  convert hn using 1
  · rfl
  · change (TopCat.Sheaf.IsFlasque.BoundedBelowComplex.globalSectionsFunctor X).map (c.f n)
        ((integerHomIso X).hom.app (K.X n)
          (Cochain.fromSingleEquiv (zero_add n) (Cochain.fromSingleMk g (zero_add n)))) =
      (TopCat.Sheaf.IsFlasque.BoundedBelowComplex.globalSectionsFunctor X).map (c.f n)
        ((integerHomIso X).hom.app (K.X n) g)
    rw [Cochain.fromSingleEquiv_fromSingleMk]

#print axioms integerHomComplexIso_id_transport
end HodgeLean.Foundations.LefschetzOneOne.StageTwo.IntegralSingular
