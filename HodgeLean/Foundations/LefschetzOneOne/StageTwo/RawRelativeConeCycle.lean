module

public import HodgeLean.Foundations.LefschetzOneOne.StageTwo.RelativeConeCanonicalCycle

public section

noncomputable section
open CategoryTheory CategoryTheory.Limits TopologicalSpace CochainComplex AlgebraicTopology.Singular
namespace HodgeLean.Foundations.LefschetzOneOne.StageTwo

/-- The fixed raw restriction-cone comparison sends the positive inclusion of an actual relative cocycle to its actual class in every degree.
Source: Bredon, Sheaf Theory, III.1; HodgeLean.RealDefs.openRawSingularRestrictionConeCohomologyEquivRelative_homologyπ, generalized in degree. -/
theorem rawRelativeCone_cycle (X : TopCat.{0}) (n : ℕ) {V W : Opens X}
    (i : W ⟶ V) (r₀ : (openRawSingularCochainComplex ℚ X V).X n)
    (c : (openRawSingularRestrictionCone ℚ X i).cycles ((n : ℕ) - 1 : ℤ))
    (hc : (openRawSingularRestrictionCone ℚ X i).iCycles _ c =
      (mappingCone.inl (HomologicalComplex.extendMap (openRawSingularRestriction ℚ X i)
        ComplexShape.embeddingUpNat)).v ((n : ℕ) : ℤ) ((n : ℕ) - 1 : ℤ) (by omega)
        (((openRawSingularCochainComplex ℚ X V).extendXIso ComplexShape.embeddingUpNat rfl).inv r₀))
    (cr : (RelativeCochainComplex ℚ (openInclusionPair X i)).cycles n)
    (hcr : (HomologicalComplex.linearDualMap (relativeChainProjection ℚ (openInclusionPair X i))).f n
      ((RelativeCochainComplex ℚ (openInclusionPair X i)).iCycles n cr) = r₀) :
    openRawSingularRestrictionConeCohomologyEquivRelative ℚ X i n
        ((openRawSingularRestrictionCone ℚ X i).homologyπ _ c) =
      (RelativeCochainComplex ℚ (openInclusionPair X i)).homologyπ n cr := by
  let P := openInclusionPair X i
  let φ := relativeCochainRestrictionInt ℚ P
  let F := forget₂ (ModuleCat ℚ) AddCommGrpCat
  let e1 := openRawSingularRestrictionConeIsoRelative ℚ X i
  let c1 := HomologicalComplex.cyclesMap e1.hom _ c
  let e2 := mappingCone.mapHomologicalComplexIso φ F
  let c2 := HomologicalComplex.cyclesMap e2.inv _ c1
  let S := (mappingCone φ).sc ((n : ℕ) - 1 : ℤ)
  let cM : (mappingCone φ).cycles ((n : ℕ) - 1 : ℤ) := (S.mapCyclesIso F).hom c2
  have s1 := ConcreteCategory.congr_hom (HomologicalComplex.homologyπ_naturality e1.hom
    ((n : ℕ) - 1 : ℤ)) c
  have s2 := ConcreteCategory.congr_hom (HomologicalComplex.homologyπ_naturality e2.inv
    ((n : ℕ) - 1 : ℤ)) c1
  have s3 := ConcreteCategory.congr_hom (HodgeLean.RealDefs.homologyπ_mapHomologyIso_hom S F) c2
  have hcM : (mappingCone φ).iCycles _ cM =
      (mappingCone.inl φ).v ((n : ℕ) : ℤ) ((n : ℕ) - 1 : ℤ) (by omega)
        ((relativeDualCochainShortComplexInt ℚ P).f.f ((n : ℕ) : ℤ)
          (((RelativeCochainComplex ℚ P).extendXIso ComplexShape.embeddingUpNat rfl).inv
            ((RelativeCochainComplex ℚ P).iCycles n cr))) := by
    have h1 := ConcreteCategory.congr_hom (S.mapCyclesIso_hom_iCycles F) c2
    have h2 := ConcreteCategory.congr_hom (HomologicalComplex.cyclesMap_i e2.inv _) c1
    have h3 := ConcreteCategory.congr_hom (HomologicalComplex.cyclesMap_i e1.hom _) c
    rw [ConcreteCategory.comp_apply] at h1 h2 h3
    rw [ConcreteCategory.comp_apply] at h2 h3
    change F.map S.iCycles cM = _
    rw [h1]
    change (((F.mapHomologicalComplex _).obj (mappingCone φ)).iCycles _ c2) = _
    rw [h2, h3, hc]
    refine (congrArg (ConcreteCategory.hom (e2.inv.f _)) (ConcreteCategory.congr_hom
      (HodgeLean.RealDefs.inl_v_mapArrowHom _ _ _ _ ((n : ℕ) : ℤ) ((n : ℕ) - 1 : ℤ) (by omega)) _)).trans ?_
    refine (ConcreteCategory.congr_hom
      (HodgeLean.RealDefs.inl_v_mapHomologicalComplexIso_inv φ F ((n : ℕ) : ℤ) ((n : ℕ) - 1 : ℤ) (by omega)) _).trans ?_
    change (mappingCone.inl φ).v ((n : ℕ) : ℤ) ((n : ℕ) - 1 : ℤ) (by omega) _ = _
    congr 1
    have hR := ConcreteCategory.congr_hom (HomologicalComplex.extendMap_f
      (HomologicalComplex.linearDualMap (relativeChainProjection ℚ P)) ComplexShape.embeddingUpNat
      (rfl : ComplexShape.embeddingUpNat.f n = ((n : ℕ) : ℤ)))
      (((RelativeCochainComplex ℚ P).extendXIso ComplexShape.embeddingUpNat rfl).inv
        ((RelativeCochainComplex ℚ P).iCycles n cr))
    simp only [ConcreteCategory.comp_apply, Iso.inv_hom_id_apply] at hR
    refine Eq.trans ?_ hR.symm
    refine Eq.trans ?_ (congrArg _ hcr).symm
    have hm : (HomologicalComplex.extendMap (openRawSingularCochainComplexIsoDual ℚ X V).hom
          ComplexShape.embeddingUpNat).f n ≫
        (HomologicalComplex.mapExtendCanonicalIso (forget₂ (ModuleCat ℚ) AddCommGrpCat)
          (HomologicalComplex.linearDualCochainComplex (SingularChainComplex ℚ (TopCat.of V)))
          ComplexShape.embeddingUpNat).inv.f n =
        ((openRawSingularCochainComplex ℚ X V).extendXIso ComplexShape.embeddingUpNat rfl).hom ≫
          (openRawSingularCochainComplexIsoDual ℚ X V).hom.f n ≫
          (forget₂ (ModuleCat ℚ) AddCommGrpCat).map
            ((HomologicalComplex.linearDualCochainComplex (SingularChainComplex ℚ (TopCat.of V))).extendXIso
              ComplexShape.embeddingUpNat rfl).inv := by
      rw [HomologicalComplex.extendMap_f _ _ (i := n) (i' := (n : ℤ)) rfl,
        HodgeLean.RealDefs.mapExtendCanonicalIso_inv_f _ _ _ (i := n) (j := (n : ℤ)) rfl]
      simp only [Category.assoc, Iso.inv_hom_id_assoc]
      first | rfl | congr 2 <;> rfl
    let K := (SingularChainComplex ℚ (TopCat.of V)).linearDualCochainComplex
    let eRaw := (openRawSingularCochainComplex ℚ X V).extendXIso ComplexShape.embeddingUpNat
      (rfl : ComplexShape.embeddingUpNat.f n = (n : ℤ))
    let eDual := K.extendXIso ComplexShape.embeddingUpNat
      (rfl : ComplexShape.embeddingUpNat.f n = (n : ℤ))
    refine (ConcreteCategory.congr_hom hm (eRaw.inv r₀)).trans ?_
    change F.map eDual.inv
      ((openRawSingularCochainComplexIsoDual ℚ X V).hom.f n (eRaw.hom (eRaw.inv r₀))) =
      eDual.inv r₀
    rw [Iso.inv_hom_id_apply]
    rfl
  have s4 := relativeCochainConeCanonical_cycle P n cr cM hcM
  rw [ConcreteCategory.comp_apply, ConcreteCategory.comp_apply] at s1 s2 s3
  dsimp only [openRawSingularRestrictionConeCohomologyEquivRelative, AddEquiv.trans_apply]
  change (relativeCochainConeCohomologyEquivCanonical ℚ P n)
    ((S.mapHomologyIso F).hom (HomologicalComplex.homologyMap e2.inv _
      (HomologicalComplex.homologyMap e1.hom _
        ((openRawSingularRestrictionCone ℚ X i).homologyπ _ c)))) = _
  rw [s1, s2]
  erw [s3]
  exact s4


#print axioms rawRelativeCone_cycle
end HodgeLean.Foundations.LefschetzOneOne.StageTwo
