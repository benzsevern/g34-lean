module

public import HodgeLean.Foundations.LefschetzOneOne.StageTwo.NormalPlaneNormalizedCoclass
public import HodgeLean.Foundations.LefschetzOneOne.StageTwo.ComplexNormalCoordinate

@[expose] public section

noncomputable section
open CategoryTheory AlgebraicTopology.Singular
namespace HodgeLean.Foundations.LefschetzOneOne.StageTwo

/-- Transport the actual relative logarithmic class through the fixed complex normal coordinate isomorphism.
Source: HodgeConjecture standardComplexRealPairIso and standardComplexLocalClass. -/
def complexNormalRelativeLogarithmicClass : RelativeCohomology ℚ (puncturedPair ℂ 1) 2 :=
  relativeCohomologyMap ℚ 2 (standardComplexRealPairIso 1).hom
    normalPlaneRelativeLogarithmicClass

/-- The transported actual relative logarithmic class has positive pairing with the fixed complex normal generator.
Source: Voisin I, Theorem 11.31; naturality of the universal-coefficient pairing. -/
theorem complexNormalRelativeLogarithmicClass_normalization :
    relativeCohomologyEquivDualHomology ℚ (puncturedPair ℂ 1) 2
      complexNormalRelativeLogarithmicClass (standardComplexLocalClass ℚ 1) = 1 := by
  have hn := HomologicalComplex.linearDualHomologyEquiv_naturality
    ((relativeChainFunctor ℚ).map (standardComplexRealPairIso 1).hom) 2
    normalPlaneRelativeLogarithmicClass (standardComplexLocalClass ℚ 1)
  change relativeCohomologyEquivDualHomology ℚ (puncturedPair ℂ 1) 2
      complexNormalRelativeLogarithmicClass (standardComplexLocalClass ℚ 1) =
    relativeCohomologyEquivDualHomology ℚ (puncturedPair ℝ 2) 2
      normalPlaneRelativeLogarithmicClass
      (relativeHomologyMap ℚ 2 (standardComplexRealPairIso 1).hom
        (standardComplexLocalClass ℚ 1)) at hn
  have hg : relativeHomologyMap ℚ 2 (standardComplexRealPairIso 1).hom
      (standardComplexLocalClass ℚ 1) = standardLocalClass ℚ 2 := by
    change (standardComplexRealRelativeHomologyIso ℚ 1).hom
      ((standardComplexRealRelativeHomologyIso ℚ 1).inv (standardLocalClass ℚ 2)) = _
    exact (standardComplexRealRelativeHomologyIso ℚ 1).inv_hom_id_apply _
  exact hn.trans ((congrArg
    (relativeCohomologyEquivDualHomology ℚ (puncturedPair ℝ 2) 2
      normalPlaneRelativeLogarithmicClass) hg).trans
        normalPlaneRelativeLogarithmicClass_normalization)

/-- The transported actual logarithmic class is the fixed positive complex normal coclass.
Source: Voisin I, Theorem 11.31; HodgeConjecture normalizedRelativeCoclass_unique. -/
theorem complexNormalRelativeLogarithmicClass_eq_normalizedCoclass :
    complexNormalRelativeLogarithmicClass = normalizedRelativeCoclass
      (standardComplexLocalClass ℚ 1) (standardComplexLocalClass_ne_zero_for_chart 1) := by
  exact normalizedRelativeCoclass_unique (standardComplexLocalClass_ne_zero_for_chart 1)
    (span_standardComplexLocalClass_eq_top_for_chart 1) _
    complexNormalRelativeLogarithmicClass_normalization

#print axioms complexNormalRelativeLogarithmicClass_eq_normalizedCoclass
#print axioms complexNormalRelativeLogarithmicClass_normalization
end HodgeLean.Foundations.LefschetzOneOne.StageTwo
