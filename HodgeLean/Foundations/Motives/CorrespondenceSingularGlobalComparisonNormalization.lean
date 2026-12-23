module

public import HodgeLean.Foundations.Motives.CorrespondenceSingularGlobalCohomologyNaturality
public import HodgeLean.Foundations.ComplexSheafSingular

@[expose] public section

/-! # The original top-open normalization of the global singular comparison
-/
noncomputable section
open CategoryTheory AlgebraicTopology.Singular
namespace HodgeLean.Foundations.Motives
set_option maxHeartbeats 200000
set_option maxRecDepth 4000

set_option backward.isDefEq.respectTransparency false in
set_option backward.isDefEq.respectTransparency.types false in
/-- The global singular-cochain map is the original top-open singular/sheaf comparison. -/
theorem singularGlobalCohomologyMap_eq_topOpen (X : TopCat.{0}) (n : ℕ)
    (v : Cohomology ℚ X n) :
    singularGlobalCohomologyMap X n v =
      HomologicalComplex.homologyMap (topOpenToGlobalSingularCochainSheafComplex ℚ X) n
        (ordinarySingularCohomologyEquivGlobalRaw ℚ X n v) := by
  have hf := ShortComplex.mapHomologyIso_inv_naturality
    ((HomologicalComplex.shortComplexFunctor (ModuleCat ℚ) (.up ℕ) n).map
      (singularCochainComplexIsoTopOpen ℚ X).hom)
    (forget₂ (ModuleCat ℚ) AddCommGrpCat)
  have ht := congrArg (fun k => k ≫
    HomologicalComplex.homologyMap (globalRawSingularCochainComplexIso ℚ X).inv n ≫
      HomologicalComplex.homologyMap (topOpenToGlobalSingularCochainSheafComplex ℚ X) n) hf
  have h := ConcreteCategory.congr_hom ht v
  simp only [ConcreteCategory.comp_apply] at h
  dsimp only [singularGlobalCohomologyMap, HodgeLean.Foundations.Program.singularGlobalComparison,
    AddMonoidHom.comp_apply]
  simp only [HomologicalComplex.homologyMap_comp, ConcreteCategory.comp_apply]
  convert h.symm using 1 <;> rfl

end HodgeLean.Foundations.Motives
