module

public import HodgeLean.RealDefs.FundamentalClass.SingularChase

@[expose] public section

noncomputable section
open CategoryTheory CochainComplex AlgebraicTopology.Singular
namespace HodgeLean.Foundations.LefschetzOneOne.StageTwo

/-- The fixed canonical cone comparison sends the positive relative inclusion cycle to its actual relative class in every degree.
Source: Bredon, Sheaf Theory, III.1; HodgeLean.RealDefs.relativeCochainConeCohomologyEquivCanonical_homologyπ, generalized in degree. -/
theorem relativeCochainConeCanonical_cycle (P : TopPair.{0}) (n : ℕ)
    (c : (RelativeCochainComplex ℚ P).cycles n)
    (cM : (mappingCone (relativeCochainRestrictionInt ℚ P)).cycles (n - 1 : ℤ))
    (hcM : (mappingCone (relativeCochainRestrictionInt ℚ P)).iCycles _ cM =
      (mappingCone.inl (relativeCochainRestrictionInt ℚ P)).v (n : ℤ) (n - 1 : ℤ)
        (by omega)
        ((relativeDualCochainShortComplexInt ℚ P).f.f (n : ℤ)
          (((RelativeCochainComplex ℚ P).extendXIso ComplexShape.embeddingUpNat rfl).inv
            ((RelativeCochainComplex ℚ P).iCycles n c)))) :
    relativeCochainConeCohomologyEquivCanonical ℚ P n
        ((mappingCone (relativeCochainRestrictionInt ℚ P)).homologyπ _ cM) =
      (RelativeCochainComplex ℚ P).homologyπ n c := by
  let K := RelativeCochainComplex ℚ P
  let cE := (K.extendCyclesIso ComplexShape.embeddingUpNat (rfl :
    ComplexShape.embeddingUpNat.f n = (n : ℤ))).inv c
  have hcE : (K.extend ComplexShape.embeddingUpNat).iCycles _ cE =
      (K.extendXIso ComplexShape.embeddingUpNat rfl).inv (K.iCycles n c) := by
    rw [← ConcreteCategory.comp_apply, HomologicalComplex.extendCyclesIso_inv_iCycles,
      ConcreteCategory.comp_apply]
  have hS := relativeDualCochainShortComplexInt_shortExact ℚ P
  have h1 := HodgeLean.RealDefs.mod_shortExactHomologyIsoCone_homologyπ (relativeDualCochainShortComplexInt ℚ P) hS
    (n - 1 : ℤ) (n : ℤ) (by omega) cE cM (hcM.trans (by rw [← hcE]; rfl))
  dsimp only [relativeCochainConeCohomologyEquivCanonical, relativeDualCochainHomologyIsoCone]
  rw [LinearEquiv.trans_apply]
  change (relativeDualCochainCohomologyEquiv ℚ P n)
    ((mappingCocone.shortExactHomologyIsoCone (relativeDualCochainShortComplexInt ℚ P) hS
      (n - 1 : ℤ) (n : ℤ) (by omega)).inv
      ((mappingCone (relativeCochainRestrictionInt ℚ P)).homologyπ _ cM)) = _
  erw [← h1, Iso.hom_inv_id_apply]
  change (K.extendHomologyIso ComplexShape.embeddingUpNat rfl).hom
    ((K.extend ComplexShape.embeddingUpNat).homologyπ _ cE) = _
  rw [← ConcreteCategory.comp_apply, HomologicalComplex.homologyπ_extendHomologyIso_hom,
    ConcreteCategory.comp_apply, Iso.inv_hom_id_apply]


#print axioms relativeCochainConeCanonical_cycle
end HodgeLean.Foundations.LefschetzOneOne.StageTwo
