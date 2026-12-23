module

public import HodgeLean.Foundations.Motives.CorrespondenceSingularGlobalCohomology

@[expose] public section

/-! # Naturality of the actual ordinary-to-global singular comparison
-/
noncomputable section
open CategoryTheory AlgebraicTopology.Singular
namespace HodgeLean.Foundations.Motives
set_option maxHeartbeats 200000
set_option maxRecDepth 4000

set_option backward.isDefEq.respectTransparency false in
set_option backward.isDefEq.respectTransparency.types false in
/-- The canonical global singular-cochain comparison commutes with every continuous pullback. -/
theorem singularGlobalCohomologyMap_naturality {X Y : TopCat.{0}} (f : X ⟶ Y)
    (n : ℕ) (v : Cohomology ℚ Y n) :
    singularGlobalCohomologyMap X n (cohomologyMap ℚ n f v) =
      HomologicalComplex.homologyMap (HodgeLean.Foundations.Program.singularGlobalSheafPullback f) n
        (singularGlobalCohomologyMap Y n v) := by
  have hf := ShortComplex.mapHomologyIso_inv_naturality
    ((HomologicalComplex.shortComplexFunctor (ModuleCat ℚ) (.up ℕ) n).map (singularCochainComplexMap ℚ f))
    (forget₂ (ModuleCat ℚ) AddCommGrpCat)
  have ht := congrArg (fun k => k ≫ HomologicalComplex.homologyMap
    (HodgeLean.Foundations.Program.singularGlobalComparison X) n) hf
  simp only [Category.assoc] at ht
  change (forget₂ (ModuleCat ℚ) AddCommGrpCat).map
      (HomologicalComplex.homologyMap (singularCochainComplexMap ℚ f) n) ≫
      (((SingularCochainComplex ℚ X).sc n).mapHomologyIso
        (forget₂ (ModuleCat ℚ) AddCommGrpCat)).inv ≫
      HomologicalComplex.homologyMap (HodgeLean.Foundations.Program.singularGlobalComparison X) n =
    (((SingularCochainComplex ℚ Y).sc n).mapHomologyIso
        (forget₂ (ModuleCat ℚ) AddCommGrpCat)).inv ≫
      HomologicalComplex.homologyMap
        (((forget₂ (ModuleCat ℚ) AddCommGrpCat).mapHomologicalComplex (.up ℕ)).map
          (singularCochainComplexMap ℚ f)) n ≫
      HomologicalComplex.homologyMap (HodgeLean.Foundations.Program.singularGlobalComparison X) n at ht
  rw [← HomologicalComplex.homologyMap_comp,
    HodgeLean.Foundations.Program.singularGlobalComparison_naturality f,
    HomologicalComplex.homologyMap_comp] at ht
  have h := ConcreteCategory.congr_hom ht v
  simp only [ConcreteCategory.comp_apply] at h
  dsimp only [singularGlobalCohomologyMap, AddMonoidHom.comp_apply]
  convert h using 1 <;> rfl

end HodgeLean.Foundations.Motives
