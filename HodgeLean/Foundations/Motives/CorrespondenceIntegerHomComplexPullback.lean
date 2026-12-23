module

public import HodgeLean.Foundations.Motives.CorrespondenceIntegerSectionsPullback

@[expose] public section

/-! # Inverse image in the actual integer-generator Hom complex
-/
noncomputable section
open CategoryTheory CochainComplex CochainComplex.HomComplex
open HodgeLean.Topology.RationalSheafComparison
namespace HodgeLean.Foundations.Motives
set_option maxHeartbeats 200000
set_option maxRecDepth 4000

set_option backward.isDefEq.respectTransparency false in
set_option backward.isDefEq.respectTransparency.types false in
/-- The literal integer-generator Hom-complex comparison intertwines inverse image and the global section map. -/
theorem integerGeneratorHomComplex_transport {X Y : TopCat.{0}} (f : X ⟶ Y)
    (K : CochainComplex (TopCat.Sheaf AddCommGrpCat Y) ℤ)
    (L : CochainComplex (TopCat.Sheaf AddCommGrpCat X) ℤ)
    (c : ((TopCat.Sheaf.pullback AddCommGrpCat f).mapHomologicalComplex (.up ℤ)).obj K ⟶ L) :
    functorHomTransport (TopCat.Sheaf.pullback AddCommGrpCat f)
        ((CochainComplex.singleFunctor _ 0).map
            (pullbackConstantsIso f (AddCommGrpCat.of ℤ)).inv ≫
          (HomologicalComplex.singleMapHomologicalComplex
            (TopCat.Sheaf.pullback AddCommGrpCat f) (.up ℤ) 0).inv.app
              ((TopCat.Sheaf.constantFunctor Y).obj (AddCommGrpCat.of ℤ))) c ≫
      (TopCat.Sheaf.homComplexSingleIntegerIsoGlobalSections X L).hom =
    (TopCat.Sheaf.homComplexSingleIntegerIsoGlobalSections Y K).hom ≫
      globalInverseImageComplexUnit f K ≫
      ((TopCat.Sheaf.IsFlasque.BoundedBelowComplex.globalSectionsFunctor X).mapHomologicalComplex
        (.up ℤ)).map c := by
  apply HomologicalComplex.Hom.ext
  funext n
  ext z
  obtain ⟨g, rfl⟩ := Cochain.fromSingleMk_surjective z n (zero_add n)
  change TopCat.Sheaf.integerConstantHomAddEquivGlobalSections (L.X n)
    (Cochain.fromSingleEquiv (zero_add n)
      (functorCochainTransport (TopCat.Sheaf.pullback AddCommGrpCat f) _ c
        (Cochain.fromSingleMk g (zero_add n)))) = _
  erw [fromSingleEquiv_functorTransport (TopCat.Sheaf.pullback AddCommGrpCat f) c
    (pullbackConstantsIso f (AddCommGrpCat.of ℤ)).inv g]
  have hn := TopCat.Sheaf.integerConstantHomAddEquivGlobalSections_naturality (c.f n)
    ((pullbackConstantsIso f (AddCommGrpCat.of ℤ)).inv ≫
      (TopCat.Sheaf.pullback AddCommGrpCat f).map g)
  have hu := integerConstantHomSections_pullback f (K.X n) g
  convert hn.trans (congrArg
    ((TopCat.Sheaf.IsFlasque.BoundedBelowComplex.globalSectionsFunctor X).map (c.f n)) hu) using 1
  · rfl
  · simp [TopCat.Sheaf.homComplexSingleIntegerIsoGlobalSections,
      CochainComplex.HomComplex.fromSingleZeroIsoPreadditiveCoyoneda]
    erw [Cochain.fromSingleEquiv_fromSingleMk]
    rfl

end HodgeLean.Foundations.Motives
