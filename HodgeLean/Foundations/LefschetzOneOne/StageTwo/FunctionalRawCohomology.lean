module

public import HodgeLean.Foundations.LefschetzOneOne.StageTwo.FunctionalRawCoefficients

@[expose] public section

/-! Functional and raw cohomology retain the literal coefficient maps. -/
noncomputable section
set_option maxHeartbeats 200000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open CategoryTheory AlgebraicTopology.Singular
namespace HodgeLean.Foundations.LefschetzOneOne.StageTwo.IntegralSingular

/-- Functional cohomology on top-open integral chains identifies with the actual raw cohomology. -/
def functionalRawCohomologyEquiv (R : Type) [CommRing R] (X : TopCat.{0}) (n : ℕ) :
    (functionalCochains (TopOpenSingularChainComplex ℤ X) (ModuleCat.of ℤ R)).homology n ≃+
      (globalRawSingularCochainComplex R X).homology n :=
  (((functionalCochains (TopOpenSingularChainComplex ℤ X) (ModuleCat.of ℤ R)).sc n
    ).mapHomologyIso (forget₂ (ModuleCat.{0} ℤ) AddCommGrpCat)).symm.addCommGroupIsoToAddEquiv.trans
      (HomologicalComplex.homologyMapIso (functionalRawIso R X) n).addCommGroupIsoToAddEquiv

/-- The actual functional/raw cohomology equivalences respect literal coefficient changes. -/
theorem functionalRawCohomologyEquiv_coefficients {R S : Type} [CommRing R] [CommRing S]
    (g : R →+ S) (X : TopCat.{0}) (n : ℕ)
    (v : (functionalCochains (TopOpenSingularChainComplex ℤ X) (ModuleCat.of ℤ R)).homology n) :
    functionalRawCohomologyEquiv S X n
      (HomologicalComplex.homologyMap
        (functionalCoefficientMap (TopOpenSingularChainComplex ℤ X)
          (ModuleCat.ofHom g.toIntLinearMap)) n v) =
    HomologicalComplex.homologyMap (globalRawCoefficients g X) n
      (functionalRawCohomologyEquiv R X n v) := by
  let F := forget₂ (ModuleCat.{0} ℤ) AddCommGrpCat
  let f := functionalCoefficientMap (TopOpenSingularChainComplex ℤ X)
    (ModuleCat.ofHom g.toIntLinearMap)
  let K := functionalCochains (TopOpenSingularChainComplex ℤ X) (ModuleCat.of ℤ R)
  let L := functionalCochains (TopOpenSingularChainComplex ℤ X) (ModuleCat.of ℤ S)
  have hf := ShortComplex.mapHomologyIso_inv_naturality
    ((HomologicalComplex.shortComplexFunctor (ModuleCat ℤ) (.up ℕ) n).map f) F
  have ht := congrArg (fun k => k ≫ HomologicalComplex.homologyMap (functionalRawIso S X).hom n) hf
  simp only [Category.assoc] at ht
  change F.map (HomologicalComplex.homologyMap f n) ≫
      ((L.sc n).mapHomologyIso F).inv ≫
        HomologicalComplex.homologyMap (functionalRawIso S X).hom n =
    ((K.sc n).mapHomologyIso F).inv ≫
      HomologicalComplex.homologyMap ((F.mapHomologicalComplex (.up ℕ)).map f) n ≫
        HomologicalComplex.homologyMap (functionalRawIso S X).hom n at ht
  rw [← HomologicalComplex.homologyMap_comp, functionalRawIso_coefficients,
    HomologicalComplex.homologyMap_comp] at ht
  have hv := ConcreteCategory.congr_hom ht v
  simp only [ConcreteCategory.comp_apply] at hv
  change HomologicalComplex.homologyMap (functionalRawIso S X).hom n
      (((L.sc n).mapHomologyIso F).inv (HomologicalComplex.homologyMap f n v)) =
    HomologicalComplex.homologyMap (globalRawCoefficients g X) n
      (HomologicalComplex.homologyMap (functionalRawIso R X).hom n
        (((K.sc n).mapHomologyIso F).inv v))
  exact hv

#print axioms functionalRawCohomologyEquiv_coefficients
end HodgeLean.Foundations.LefschetzOneOne.StageTwo.IntegralSingular
